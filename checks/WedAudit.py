"""Cross-check Lean wedge counts against the four OEIS data snapshots.
Usage: python3 WedAudit.py WedEval.log directory-of-seq-files
"""
from itertools import accumulate
from pathlib import Path
import ast,sys
def oeis(seq):
    lines = (Path(sys.argv[2]) / (seq+'.seq')).read_text().splitlines()
    values = ''.join(l.split()[2] for l in lines if l[:2] in ('%S','%T','%U'))
    return [int(a) for a in values.split(',') if a]
lines=Path(sys.argv[1]).read_text().strip().splitlines()
assert len(lines)==4
for i,(seq,total) in enumerate([('A194441','A194440'),('A194443','A194442')]):
    direct=ast.literal_eval(lines[i])
    run=[int(a) for a in lines[i+2].split(',')]
    assert direct==run[:len(direct)]
    for tag,values in ((seq,run),(total,list(accumulate(run)))):
        expected=oeis(tag)
        assert values[:len(expected)]==expected, (tag,len(expected),len(values))
        print(f'{tag} agrees on every listed term from 0 to {len(expected)-1}')
