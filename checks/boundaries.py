"""Regrow both triangles under five interpretations, changing one rule at a time."""
from itertools import accumulate, islice

from check_charts import process
from snapshots import read


def increments(kind, boundary, length):
    stages = islice(process(kind, boundary=boundary), length - 1)
    return [0] + [len(s[1]) for s in stages]


# First differing index, variant increment, published increment.
expected = {
    'back': (2, 4, 2),
    'interior': (3, 0, 4),
    'both': (3, 2, 4),
    'unbounded': (4, 8, 4),
}

checked = 0
for kind, totals, new in [('W', 'A194440', 'A194441'), ('N', 'A194442', 'A194443')]:
    published, cumulative = read(new), read(totals)
    growth = increments(kind, 'source', len(published))
    assert growth == published
    assert list(accumulate(growth))[:len(cumulative)] == cumulative
    checked += len(published) + len(cumulative)
    for rule, mismatch in expected.items():
        actual = increments(kind, rule, len(published))
        first = next((n, a, b) for n, (a, b) in enumerate(zip(actual, published)) if a != b)
        assert first == mismatch, (new, rule, first)
        print(f'{new} {rule}: round {first[0]} gives {first[1]}, published {first[2]}')
assert checked == 247
print(f'Source rule matches all {checked} triangle values.')
