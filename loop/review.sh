#!/bin/sh
# Send one chunk to the reviewer and save its review.
#
# Usage, from the repo root:
#   loop/review.sh <chunk.md> <round> [context files...]
#
# The reviewer is Claude Opus 5.5 at max effort. Each round is a new Claude Code session that
# keeps no record of itself, so it cannot be resumed and it knows nothing of earlier rounds
# except what this script hands it. It can read, search and list the files of this repository
# and run `lake build`. It cannot edit or write a file, run any other command, or reach the web.
# It is given the instructions in loop/reviewer-prompt.md, then the chunk, this round's Lean
# build log, the list of commits and the context files, and nothing else. The review is written
# once to reviews/<chunk name>-round<round>.md and never edited.
#
# If the reviewer ends without a SCORE line, nothing is saved as a review. Run the same command
# once more before counting the round as failed.
set -eu

chunk=$1
round=$2
shift 2
for file in "$chunk" "$@"; do
  [ -f "$file" ] || { echo "no such file: $file" >&2; exit 1; }
done
name="$(basename "$chunk" .md)-round$round"
out="reviews/$name.md"
log="reviews/$name-lake-build.txt"
commits="reviews/$name-commits.txt"

if [ -e "$out" ]; then
  echo "$out already exists; a review is never overwritten" >&2
  exit 1
fi
mkdir -p reviews

# Put the Lean toolchain named in lean/lean-toolchain on PATH, so that
# `lake build --dir=lean` works from the repo root, for this script and for the reviewer.
PATH="$(dirname "$(cd lean && "$HOME/.elan/bin/elan" which lake)"):$PATH"
export PATH

# Everything saved goes through this: strip terminal colour codes and turn this machine's
# absolute paths into repo-relative ones.
clean() {
  sed -e 's/\x1b\[[0-9;]*m//g' -e "s|$PWD/||g" -e "s|$PWD|.|g" -e "s|$HOME|~|g"
}

# Record the Lean build as it stands for this round.
lake build --dir=lean 2>&1 | clean > "$log"

# Record the commits as they stand for this round, oldest first: short hash, time in UTC, subject.
# The reviewer cannot run git, and it needs the order of the commits to check what was written
# before what. The times are those of the machine that made the commits.
TZ=UTC git log --reverse --date=format-local:'%Y-%m-%d %H:%M UTC' --format='%h  %ad  %s' > "$commits"

# Print the whole message: the instructions, then the chunk with line numbers, the build log,
# the commits and the context files, each under a line that names its path.
message() {
  cat loop/reviewer-prompt.md
  echo
  echo "Chunk to review: $chunk"
  echo "Review round: $round"
  echo "Lean build log for this round: $log"
  echo "Commits so far, oldest first: $commits"
  echo "Context files: $*"
  echo
  echo "The contents of the files named above follow, each under a line with its path, so you do"
  echo "not need to open them. The chunk has line numbers added. You can still open any other file."
  echo
  echo "===== $chunk (with line numbers) ====="
  nl -ba -w1 -s': ' "$chunk"
  echo
  for file in "$log" "$commits" "$@"; do
    echo "===== $file ====="
    cat "$file"
    echo
  done
}

# The reviewer starts as its own session. Drop every variable that Claude Code or the task
# runner set for the researcher's session, so that none of it carries over.
for v in $(env | sed -n 's/^\(CLAUDE[A-Z_]*\)=.*/\1/p; s/^\(FM_[A-Z_]*\)=.*/\1/p'); do
  unset "$v"
done

# --restricted and --safe-mode leave out this machine's settings, instructions, hooks, plugins
# and tool servers. The tool flags leave the reviewer the three reading tools and one command.
# With no one to answer a permission prompt, anything else is refused.
raw=$(mktemp)
message "$@" |
  claude -p --model claude-opus-5-5 --effort max --no-session-persistence \
    --restricted --safe-mode --permission-mode dontAsk --permission-prompts none \
    --tools "Read,Grep,Glob,Bash" --allowedTools "Bash(lake build:*)" \
    --disallowedTools "Edit,Write,NotebookEdit,WebFetch,WebSearch" \
  2>&1 | clean > "$raw"

# Keep the output as a review only if the reviewer finished with a score.
if ! grep -q '^SCORE:' "$raw"; then
  echo "no SCORE line; the raw output is in $raw and ends:" >&2
  tail -n 15 "$raw" >&2
  exit 1
fi
mv "$raw" "$out"
grep '^SCORE:' "$out" | tail -n 1
