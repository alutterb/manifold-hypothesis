"""Download one source and save it as plain text, so its quotations can be checked.

Usage: python3 -I loop/save_source.py <key> <url> <folder>

Writes <folder>/<key>/raw.pdf or raw.html, and <folder>/<key>/text.txt. A PDF is turned into
text with the `pdftotext` program, in reading order, so the two columns of a page are not mixed.
A web page has its tags, scripts and styles removed. An arXiv abstract link is saved as the
paper's PDF, because most quotations come from the body of the paper.
The saved texts are kept outside this repository, because most sources are under copyright.
"""
import html.parser
import pathlib
import subprocess
import sys
import urllib.request

key, url, folder = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
target = folder / key
target.mkdir(parents=True, exist_ok=True)
url = url.replace("://arxiv.org/abs/", "://arxiv.org/pdf/")

request = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (source check)"})
with urllib.request.urlopen(request, timeout=60) as response:
    data = response.read()

if data[:4] == b"%PDF":
    (target / "raw.pdf").write_bytes(data)
    subprocess.run(["pdftotext", str(target / "raw.pdf"), str(target / "text.txt")], check=True)
else:
    (target / "raw.html").write_bytes(data)

    class Text(html.parser.HTMLParser):
        """Collect the page's text, leaving out scripts and styles."""

        def __init__(self):
            super().__init__()
            self.parts = []
            self.skip = 0

        def handle_starttag(self, tag, attrs):
            if tag in ("script", "style"):
                self.skip += 1

        def handle_endtag(self, tag):
            if tag in ("script", "style") and self.skip:
                self.skip -= 1
            if tag in ("p", "div", "br", "li", "tr", "h1", "h2", "h3", "h4", "td", "th"):
                self.parts.append("\n")

        def handle_data(self, data):
            if not self.skip:
                self.parts.append(data)

    parser = Text()
    parser.feed(data.decode("utf-8", errors="replace"))
    (target / "text.txt").write_text("".join(parser.parts))

print(key, len((target / "text.txt").read_text(errors="replace")), "characters")
