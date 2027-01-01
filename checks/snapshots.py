"""Read the zero-based numeric fields of the stored OEIS snapshots."""
from pathlib import Path


def read(name):
    path = Path(__file__).resolve().parents[1] / 'data' / (name + '.seq')
    rows = path.read_text().splitlines()
    assert any(line.startswith(f'%O {name} 0,') for line in rows)
    fields = [line.split()[2] for line in rows if line[:2] in ('%S', '%T', '%U')]
    return [int(term) for term in ''.join(fields).split(',')]
