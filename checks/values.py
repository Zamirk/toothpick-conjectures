"""Recompute the original signed expression through the last A194271 data point."""
from pathlib import Path
from check_charts import process
from itertools import islice,accumulate
def read(n):
    path=Path(__file__).resolve().parents[1]/'data'/(n+'.seq')
    rows=path.read_text().splitlines()
    assert any(line.startswith('%O '+n+' 0,') for line in rows)
    return list(map(int,''.join(line.split()[2] for line in rows if line[:2] in ('%S','%T','%U')).split(',')))
a=read('A194271')
b=read('A194441')
c=read('A194443')
d=read('A010694')
total=read('A194270')
assert all(v==(2,4)[n%2] for n,v in enumerate(d))
full=[0]+[len(s[1]) for s in islice(process('F'),len(a)-1)]
assert list(accumulate(full))[:len(total)]==total
mismatches=[(n,v,full[n]) for n,v in enumerate(a) if v!=full[n]]
assert mismatches==[(56,376,392)]
for n in range(3,len(a)):
    rhs=4*(b[n-1]-d[n])+2*(c[n]-d[n+1])+2*(c[n+2]-d[n+1])+8
    assert rhs==full[n]
    if n in [3,13,56]:
        print(f'n={n} | 4×({b[n-1]}−{d[n]}) + 2×({c[n]}−{d[n+1]}) + 2×({c[n+2]}−{d[n+1]}) + 8 = {rhs} | direct graph {full[n]} | OEIS {a[n]}')
print(f'The formula evaluated using only auxiliary tables matches the growing graph for n=3 through {len(a)-1}.')
print('Differences (round, printed, model)',mismatches)
