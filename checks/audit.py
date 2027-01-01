"""Private audit of interpretations of OEIS A194270 (Python 3.10+).
Coordinates are exact small Gaussian integers. No third-party dependencies."""
from collections import Counter, defaultdict
import sys
from pathlib import Path

def data(name):
    folder = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1] / 'data'
    source = folder / (name + '.seq')
    return list(map(int,''.join(line.split()[2] for line in source.read_text().splitlines() if line[:2] in ('%S','%T','%U')).split(',')))

def xy(z):
    return int(z.real),int(z.imag)

def forks(v):
    scale = 2 if v.real and v.imag else 1
    return (v*(1+1j)/scale, v*(1-1j)/scale)

class Run:
    def __init__(self, mode='standard'):
        self.mode = mode
        self.degree = Counter()
        self.occ = {}
        self.arrows = defaultdict(list)
        self.old = []
        self.edges = {}
        self.add({frozenset((0j,1+1j))},1)
        self.counts = [0,1]
        self.logs = {}

    def add(self,new,n):
        # Every edge on this grid is primitive. Its doubled midpoint
        # uniquely identifies it, except for a pair of crossing diagonals.
        self.old = new
        for edge in new:
            p,q = edge
            self.edges[edge]=n
            self.occ[p+q]=edge
            self.arrows[p].append((n,q))
            self.arrows[q].append((n,p))
            self.degree.update((p,q))

    def step(self):
        n = len(self.counts)
        mode = self.mode
        # Degree one in the whole figure, incident to the previous batch.
        tips = {p for e in self.old for p in e if self.degree[p]==1}
        if mode=='retry':
            tips = {p for p in self.degree if self.degree[p]==1}
        claims=defaultdict(set)
        children=defaultdict(set)
        mid=defaultdict(set)
        land=Counter()
        for p in tips:
            prev = self.arrows[p][0][1]
            for u in forks(p-prev):
                q = p+u
                edge = frozenset([p,q])
                claims[edge].add(p)
                children[p].add(edge)
                mid[p+q].add(edge)
                land[q]+=1
        stats=Counter(tips=len(tips),claims=2*len(tips),distinct=len(claims))
        new=set()
        conflicts=defaultdict(set)
        for e,ps in claims.items():
            a,b=e
            qs=e-ps
            m=a+b
            if len(ps)>1: conflicts['duplicate'].add(e)
            assert e not in self.edges  # no overlap with an older edge
            if m in self.occ: conflicts['old_cross'].add(e)
            if len(mid[m])>1: conflicts['simul_cross'].add(e)
            if any(self.degree[q] for q in qs): conflicts['old_target'].add(e)
            if any(self.degree[q]==1 for q in qs): conflicts['exposed_target'].add(e)
            if any(q in tips for q in qs): conflicts['fresh_target'].add(e)
            if any(land[q]>1 for q in qs): conflicts['shared_target'].add(e)
            if mode=='reject_old' and (not qs or e in conflicts['old_target']): continue
            if mode=='reject_nontip' and e in conflicts['old_target'] and e not in conflicts['exposed_target']: continue
            if mode=='reject_exposed' and e in conflicts['exposed_target']: continue
            if mode=='reject_shared' and e in conflicts['shared_target']: continue
            if mode=='reject_double' and len(ps)>1: continue
            if e in conflicts['old_cross'] and mode!='allow_old_cross': continue
            if e in conflicts['simul_cross']:
                if mode=='prefer_up':
                    if (a.real-b.real)*(a.imag-b.imag)<0: continue
                elif mode!='allow_simul_cross': continue
            new.add(e)
        if mode=='all_or_none':
            new={e for e in new if any(children[p]<=new for p in claims[e])}
        if mode=='veto_old_pair':
            new={e for e in new if any(not (children[p] & conflicts['old_cross']) for p in claims[e])}
        for c,es in conflicts.items(): stats[c]=len(es)
        stats.update({'kept_'+c:len(es&new) for c,es in conflicts.items()})
        stats.update({'tips_'+str(k):v for k,v in Counter(len(es&new) for es in children.values()).items()})
        self.logs[n]=stats,conflicts,children,new
        self.add(new,n)
        self.counts.append(len(new))
    def run(self,n):
        while len(self.counts)<=n: self.step()
        return self

def contact(run,n,p):
    """Incident edges at both targets, with incoming diagonal normalized to NE."""
    assert n%2==0
    pre=run.arrows[p][0][1]
    sign=(1+1j)/(p-pre)
    def canon(z): return (z-p)*sign
    targets = [p+x for x in forks(p-pre)]
    def signature(f):
        return tuple(sorted((age==n,xy(f(canon(q))),xy(f(canon(z))))
                 for q in targets for age,z in run.arrows[q] if age<=n))
    return min(signature(lambda x:x),signature(lambda z:z.imag+1j*z.real))

def trace(r):
    for n in [55,56]:
        stats,coll,children,new=r.logs[n]
        print('Round',n,{k:stats[k] for k in sorted(stats) if stats[k]})
        assert all((sum(xy(p)) - (n-1)//2)%2==0 for p in children)
        print('Crossed edges by birth stage',dict(Counter(r.edges[r.occ[sum(e)]]for e in coll['old_cross'])))
        print('Incoming multiplicity outside the source set',
              dict(Counter(Counter(q for e in new for q in e if q not in children).values())))
        print('Existing target degrees',
              dict(Counter(sum(age<n for age,q in r.arrows[p]) for e in (new&coll['old_target']) for p in e-children.keys())))
    seen={}
    for n in range(2,56,2):
        for p in sorted(r.logs[n][2],key=xy):
            assert r.logs[n][2][p]<=r.logs[n][3]
            seen.setdefault(contact(r,n,p),(n,xy(p)))
    now=defaultdict(list)
    for p in sorted(r.logs[56][2],key=xy):
        now[contact(r,56,p)].append(xy(p))
    print('Stage 56 contact patterns (multiplicity, example, first occurrence, earlier example)')
    for row in sorted([(len(ps),ps[0],*seen[key]) for key,ps in now.items()],key=lambda row:row[2]):
        print(row)
    assert len(now)==7
    special=sorted([p for p,es in r.logs[56][2].items() if len(es&r.logs[56][1]['old_target'])==1],key=xy)
    print('Exactly one old destination', [xy(p) for p in special])
    for p in [34+3j,33+3j,34+4j]:
        print(xy(p),'incident edges by birth',sorted((age,xy(q)) for age,q in r.arrows[p]))

def audit():
    a,total,b,c,d=map(data,('A194271','A194270','A194441','A194443','A010694'))
    s=Run().run(56)
    print('Standard counts',s.counts)
    print('A194270 last stage',len(total)-1)
    assert all(sum(s.counts[:n+1])==v for n,v in enumerate(total))
    diff=[(n,s.counts[n],v) for n,v in enumerate(a) if n<=56 and s.counts[n]!=v]
    print('A194271 differences to 56 (stage, simulated, table)',diff)
    assert diff==[(56,392,376)]
    def formula(n):
        return 4*(b[n-1]-d[n])+2*(c[n]-d[n+1])+2*(c[n+2]-d[n+1])+8
    print('Formula inputs at 56 (b55, c56, c58, d56, d57), result',
          (b[55],c[56],c[58],d[56],d[57]),formula(56))
    assert all(formula(n)==s.counts[n] for n in range(3,57))
    for key in ['duplicate','old_cross','simul_cross','old_target','shared_target','exposed_target','fresh_target','tips_0','tips_1']:
        print('First occurrence',key,next(((n,log[0][key]) for n,log in s.logs.items() if log[0][key]),None))
    trace(s)
    for mode in ['reject_old','reject_nontip','reject_exposed','reject_shared','reject_double','all_or_none','veto_old_pair','retry','prefer_up','allow_simul_cross','allow_old_cross']:
        t=Run(mode)
        for n in range(2,57):
            t.step()
            if t.logs[n][3]!=s.logs[n][3]:
                print(mode,'first different geometry (stage, variant, standard)', (n,t.counts[n],s.counts[n]))
                break
        else: print(mode,'same geometry through 56')

if __name__=='__main__':
    audit()
