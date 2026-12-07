"""Check that each double-quoted passage of a text appears in a saved source text.

Usage: python3 -I check_quotes.py <file.md> <sources-dir> [shortest quote, default 25] [--by-entry]

The saved texts are the *.txt files under <sources-dir>, one folder per source key. Without
--by-entry a passage counts as found if it appears in any of them, so the check does not show
which source it comes from. With --by-entry, a passage under a heading "### [Key]" is looked for
only in the folder <sources-dir>/Key. That is the check for the source ledger.

A passage shorter than the stated number of characters is counted and not checked.
Quotation marks are paired line by line, so a short quoted word does not shift the pairing.
A line with an odd number of quotation marks is reported.
Whitespace, curly quotes, accented letters, markdown emphasis marks and PDF line-break hyphens are
normalised on both sides. A quote also counts as found if it matches once all spaces and hyphens
are ignored (for letter-spaced PDFs). " ... " inside a quote marks an omission.
"""
import pathlib
import re
import sys
import unicodedata


def norm(text):
    # A PDF may store ö as o plus a combining mark, and "fi" as one joined character.
    text = unicodedata.normalize("NFKC", text)
    text = text.replace("’", "'").replace("‘", "'").replace("“", '"').replace("”", '"')
    text = text.replace("–", "-").replace("—", "-").replace(" ", " ").replace("¾", "-")
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)  # markdown links -> their text
    text = text.replace("\\%", "%")  # a LaTeX-escaped percent sign in an arXiv abstract
    text = re.sub(r"[*_​⁠⁡⁢⁣]", "", text)  # emphasis marks, zero-width chars
    text = re.sub(r"\n\s*\d{1,3}\s*\n", "\n", text)  # a line holding only a page number
    text = re.sub(r"-\s*\n\s*", "", text)  # hyphen at a PDF line break
    text = re.sub(r"\s+", " ", text)
    return text


by_entry = "--by-entry" in sys.argv
args = [a for a in sys.argv[1:] if a != "--by-entry"]
shortest = int(args[2]) if len(args) > 2 else 25
root = pathlib.Path(args[1])


def load(folder):
    """The saved texts under a folder, in the three forms a passage is compared with."""
    corpus = ""
    for path in sorted(folder.rglob("*.txt")):
        corpus += " " + norm(path.read_text(errors="replace"))
    # Some PDFs come out letter-spaced, so the last resort ignores all spaces and hyphens.
    return corpus, corpus.replace("- ", ""), re.sub(r"[\s-]", "", corpus)


everything = load(root)
texts, entry = everything, None

missing = 0
checked = 0
skipped = 0
text = pathlib.Path(args[0]).read_text().replace("“", '"').replace("”", '"')
for number, line in enumerate(text.split("\n"), 1):
    if by_entry and line.startswith("#"):
        heading = re.match(r"### \[([A-Za-z0-9]+)\]", line)
        entry = heading.group(1) if heading else None
        texts = load(root / entry) if entry else everything
    line = re.sub(r"`[^`]*`", "", line)  # code is not a quotation
    pieces = line.split('"')
    if len(pieces) % 2 == 0:
        missing += 1
        print(f"UNPAIRED quotation mark on line {number}")
        continue
    for quote in pieces[1::2]:
        for part in quote.split(" ... "):
            part = norm(part).strip(" .,;:")
            if len(part) < shortest:
                skipped += 1
                continue
            checked += 1
            corpus, corpus_nohyphen, corpus_bare = texts
            if (part not in corpus and part.replace("- ", "") not in corpus_nohyphen
                    and re.sub(r"[\s-]", "", part) not in corpus_bare):
                missing += 1
                where = f" in the saved text of [{entry}]" if entry else ""
                print(f"NOT FOUND{where} (line {number}):", part[:160])
print(f"checked {checked} passages, {missing} not found, {skipped} too short to check")
