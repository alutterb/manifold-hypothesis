"""Check that each double-quoted passage of a text appears word for word in a saved source text.

Usage: python3 -I check_quotes.py <file.md> <sources-dir> [shortest quote to check, default 25]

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


shortest = int(sys.argv[3]) if len(sys.argv) > 3 else 25
corpus = ""
for path in sorted(pathlib.Path(sys.argv[2]).rglob("*.txt")):
    corpus += " " + norm(path.read_text(errors="replace"))
corpus_nohyphen = corpus.replace("- ", "")
# Some PDFs come out letter-spaced, so the last resort ignores all spaces and hyphens.
corpus_bare = re.sub(r"[\s-]", "", corpus)

missing = 0
checked = 0
skipped = 0
text = pathlib.Path(sys.argv[1]).read_text().replace("“", '"').replace("”", '"')
for number, line in enumerate(text.split("\n"), 1):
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
            if (part not in corpus and part.replace("- ", "") not in corpus_nohyphen
                    and re.sub(r"[\s-]", "", part) not in corpus_bare):
                missing += 1
                print(f"NOT FOUND (line {number}):", part[:160])
print(f"checked {checked} passages, {missing} not found, {skipped} too short to check")
