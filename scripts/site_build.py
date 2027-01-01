"""Build the portable static site. This command never contacts GitHub."""
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[1]
NOTE = 'Toothpick-conjectures.pdf'


def build(destination):
    destination.mkdir(parents=True, exist_ok=False)
    for name in ('growth.js', 'app.js', 'style.css', 'proof.js', 'proof-model.js', 'proof.css'):
        shutil.copyfile(ROOT / 'explorer' / name, destination / name)
    shutil.copyfile(ROOT / NOTE, destination / NOTE)
    shutil.copyfile(ROOT / 'LICENSE', destination / 'LICENSE.txt')
    for name in ('index.html', 'proof.html'):
        page = (ROOT / 'explorer' / name).read_text(encoding='utf-8')
        if page.count('../' + NOTE) != 1:
            raise ValueError(f'Check the link to the illustrated notes in {name}')
        (destination / name).write_text(page.replace('../' + NOTE, NOTE), encoding='utf-8')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 scripts/site_build.py NEW_DIRECTORY')
    build(Path(sys.argv[1]))
