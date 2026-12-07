"""Check that each double-quoted passage in the ledger appears verbatim in some downloaded source text.

Usage: python3 -I check_quotes.py <ledger.md> <sources-dir>
Whitespace, curly quotes, accented letters, markdown emphasis marks and PDF line-break hyphens are
normalised on both sides.
Quotes shorter than 25 characters are skipped (too short to be meaningful).
A quote also counts as found if it matches once all spaces and hyphens are ignored (for letter-spaced PDFs).
"""
import pathlib
import re
import sys
import unicodedata


def norm(text):
    # A PDF may store ö as o plus a combining mark, and "fi" as one joined character.
    text = unicodedata.normalize("NFKC", text)
    text = text.replace("’", "'").replace("‘", "'").replace("“", '"').replace("”", '"')
    text = text.replace("–", "-").replace("—", "-").replace(" ", " ").replace("¾", "-")
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)  # markdown links -> their text
    text = text.replace("\\%", "%")  # a LaTeX-escaped percent sign in an arXiv abstract
    text = re.sub(r"[*_​⁠⁡⁢⁣]", "", text)  # emphasis marks, zero-width chars
    text = re.sub(r"\n\s*\d{1,3}\s*\n", "\n", text)  # a line holding only a page number
    text = re.sub(r"-\s*\n\s*", "", text)  # hyphen at a PDF line break
    text = re.sub(r"\s+", " ", text)
    return text


ledger = pathlib.Path(sys.argv[1]).read_text()
corpus = ""
for path in sorted(pathlib.Path(sys.argv[2]).rglob("*.txt")):
    corpus += " " + norm(path.read_text(errors="replace"))
corpus_nohyphen = corpus.replace("- ", "")
# Some PDFs come out letter-spaced, so the last resort ignores all spaces and hyphens.
corpus_bare = re.sub(r"[\s-]", "", corpus)

missing = 0
checked = 0
for quote in re.findall(r'"([^"\n]{25,})"', ledger.replace("“", '"').replace("”", '"')):
    for part in quote.split(" ... "):
        part = norm(part).strip(" .,;:")
        if len(part) < 25:
            continue
        checked += 1
        if (part not in corpus and part.replace("- ", "") not in corpus_nohyphen
                and re.sub(r"[\s-]", "", part) not in corpus_bare):
            missing += 1
            print("NOT FOUND:", part[:160])
print(f"checked {checked} passages, {missing} not found")
