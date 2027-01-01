"""Finite audit of the geometric comparison. Run python3 check_charts.py [maximum-stage]."""
from collections import defaultdict, deque
from itertools import chain
from sys import argv
from sim import D, edge, step, opp

def process(kind, *, boundary='source'):
    if boundary not in {'source', 'both', 'interior', 'unbounded', 'back'}:
        raise ValueError(boundary)
    if kind not in {'N', 'W'} and boundary != 'source':
        raise ValueError('Boundary variants apply to triangles only')

    def allowed(x, y):
        if boundary == 'unbounded':
            return True
        if kind == 'W':
            return x > 2*abs(y) if boundary == 'interior' else w_eligible(x,y)
        if kind == 'N':
            return (x < 2*y and y < 2*x) if boundary == 'interior' else n_eligible(x,y)
        return True

    if kind == 'P':
        tips={D[d]:d for d in (0,2,4,6)}
    else:
        d=0 if kind == 'W' else 1
        tips={D[d]:d}
    add={edge((0,0),p) for p in tips}
    if kind=='F': tips[(0,0)]=5
    if boundary == 'back':
        tips[(0,0)] = (d+4)%8
    used,vertices=set(add),set(tips)|{(0,0)}
    while True:
        candidates=defaultdict(list)
        for p,d in tips.items():
            for i in ((d-1)%8,(d+1)%8):
                q=step(p,i)
                if boundary == 'both' and not allowed(*q):
                    continue
                candidates[edge(p,q)].append((p,i,q))
        accepted={e for e in candidates if e not in used and opp(e) not in used and opp(e) not in candidates}
        yield tips, add, vertices, used, {e:candidates[e] for e in accepted}
        incoming=defaultdict(list)
        for e in accepted:
            for p,d,q in candidates[e]:
                if q not in vertices: incoming[q].append(d)
        tips={q:l[0] for q,l in incoming.items() if len(l)==1 and allowed(*q)}
        add=accepted
        used.update(add)
        vertices.update(incoming)

def w_eligible(x,y):return x>=2*abs(y)
def n_eligible(x,y):return x<=2*y and y<=2*x

def transform(f,p): return f(*p)
def lift_edge(f,e): return edge(*(transform(f,p) for p in e))
def lift_tips(f,tips):
    return {transform(f,p):D.index(tuple(a-b for a,b in zip(transform(f,step(p,d)),transform(f,p)))) for p,d in tips.items()}

def shifted(s,f):
    return lift_tips(f,s[0]), {lift_edge(f,e) for e in s[4]}

def nbase(s,f):
    tips,_,vertices,used,_=s
    def high(p): return n_eligible(*p) and sum(p)>=9
    top={(3,6),(4,5),(5,4),(6,3)}
    child={(x+1,y+1) for x,y in top}
    assert {q for p in vertices if high(q:=transform(f,p))}==top|child
    assert {(3,5),(5,3)} <= {transform(f,p) for p in vertices}
    assert {q:d for q,d in lift_tips(f,tips).items() if high(q)}=={p:1 for p in child}
    actual={e for old in used if opp(old) for e in [lift_edge(f,old)] if all(n_eligible(*p) and sum(p)>=8 for p in e)}
    assert actual=={edge((4,5),(5,4))}|{edge(p,step(p,1)) for p in top}

def check(T):
    F,P,W,N=map(process,'FPWN')
    # W and P clocks are a step behind F. N snapshots are at t and t+2.
    n=deque((next(N),next(N)),maxlen=3)
    plus=[lambda x,y:(x,y),lambda x,y:(-y,x),lambda x,y:(-x,-y),lambda x,y:(y,-x)]
    full=[lambda x,y:(x,y),lambda x,y:(y,x),lambda x,y:(1-x,1-y),lambda x,y:(1-y,1-x)]
    def translate(f,u,v,sy=1):return lambda x,y:f(x+u,sy*y+v)
    identity=lambda x,y:(x,y)
    for t in range(1,T+1):
        a=next(F);n.append(next(N));b,c=n[0],n[2]
        if t==1:continue
        w,p=next(W),next(P)
        if t==5: nbase(a,lambda x,y:(x+2,3-y))
        if t==7:
            nbase(a,identity)
            nbase(p,lambda x,y:(x+1,y+1))
        if t<3:continue
        H=[shifted(w,translate(f,1,1)) for f in full]+[shifted(b,f) for f in (full[0],full[2])]+[shifted(c,translate(f,-2,3,-1)) for f in (full[0],full[1])]
        G=[shifted(w,f) for f in plus]+[shifted(b,translate(f,-1,-1)) for f in plus]
        for s,charts in ((a,H),(p,G)):
            # Compare entire tip-direction sets and next accepted edge sets.
            assert set(s[0].items())==set().union(*(set(d.items()) for d,_ in charts)),t
            assert set(s[4])==set().union(*(z for _,z in charts)),t
            assert sum(len(z) for _,z in charts)-len(s[4])==16,t
        assert len(a[1])==4*len(w[1])+2*len(b[1])+2*len(c[1])-16,t
        assert len(p[1])==4*len(w[1])+4*len(b[1])-16,t
        if t in (10,18,34,56,64,66,130,258,514): print(t,len(a[1]),len(w[1]),len(b[1]),len(c[1]),len(p[1]))
    print('All checks passed through global stage',T)
if __name__=='__main__':check(int(argv[1]) if len(argv)>1 else 130)
