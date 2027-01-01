"""Check the local reading paths and package the standalone site in a temporary directory."""
from html.parser import HTMLParser
from pathlib import Path
import re
import tempfile
from urllib.parse import unquote
from xml.etree import ElementTree
from site_build import build, NOTE

ROOT = Path(__file__).resolve().parents[1]


def local(origin, ref):
    if ref.startswith(('data:', 'https://', 'http://', '#')):
        return
    relative, _, _ = ref.partition('#')
    target = (origin.parent / unquote(relative)).resolve()
    assert target.is_relative_to(ROOT) and target.exists(), (origin, ref)


class Links(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.path = path
        self.feed(path.read_text(encoding='utf-8'))

    def handle_starttag(self, tag, attrs):
        for k, v in attrs:
            if k in ('href', 'src'):
                if tag != 'a':
                    assert not v.startswith(('//', 'https:', 'http:')), v
                local(self.path, v)


for folder in [ROOT, ROOT/'verification', ROOT/'checks', ROOT/'explorer', ROOT/'notes', ROOT/'data']:
    for path in folder.glob('*.md'):
        for link in re.findall(r'\]\(([^ )]+)\)', path.read_text()):
            local(path, link)
    for path in folder.glob('*.html'):
        Links(path)
for svg in (ROOT / 'figures').glob('*.svg'):
    el = ElementTree.parse(svg).getroot()
    assert el.find('{*}title') is not None and el.find('{*}desc') is not None
assert (ROOT / NOTE).read_bytes().startswith(b'%PDF-')
with tempfile.TemporaryDirectory(dir=ROOT) as temp:
    site = Path(temp) / 'site'
    build(site)
    assert {p.name for p in site.iterdir()} == {
        'index.html', 'app.js', 'style.css', 'growth.js', NOTE, 'LICENSE.txt',
        'proof.html', 'proof-model.js', 'proof.js', 'proof.css'
    }
    assert (site / 'LICENSE.txt').read_bytes() == (ROOT / 'LICENSE').read_bytes()
    for page in site.glob('*.html'):
        Links(page)
        assert '../' not in page.read_text()
print('Checked local links, SVG descriptions and the offline explorer and walkthrough.')
