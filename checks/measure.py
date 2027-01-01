"""Measure ink at lattice segments in Pol's original drawings (macOS).
This is a finite comparison, separate from the proof. Supply the four
JPEGs as 062.jpg, 063.jpg, 064.jpg and 066.jpg in one directory.
"""
from pathlib import Path
import math,sys,subprocess,hashlib
from check_charts import process
from sim import edge
from itertools import islice
# Lattice origin and two grid vectors (grid paper in the scanned figures).
cfg={
62:('W',32,(1179,169),(-.21,58.77),(59.14,-.02),'0f747508878c7833729c71b1ac741e07465b40c735dac6439c8e466607dbd9a3'),
63:('W',64,(1055,84),(-.02,29.46),(29.58,-.01),'7572ddad50418cc9d33b41f26101686ca710ae24fb85034d6f9b7ed58b2bbd1e'),
64:('N',32,(229,230),(59.14,.015),(-.23,58.82),'79d9fdc106241272bebf68dc3754abf46f9370256cccaab9cecf87f85497ccd4'),
66:('N',64,(116,113),(29.53,.0),(-.05,29.43),'76475f9d457d6494ff52d5b545c812d0f149be163cb2230a943a72e70701ea60')}
def measure(i,folder):
    kind,n,(ox,oy),(ux,uy),(vx,vy),digest=cfg[i]
    path=folder/f'0{i}.jpg'
    assert hashlib.sha256(path.read_bytes()).hexdigest()==digest
    head,raw=subprocess.check_output([str(Path('scan').resolve()),str(path)]).split(b'\n',1)
    w,h=map(int,head.split())
    assert len(raw)==w*h
    edges=next(islice(process(kind),n-1,None))[3]
    coords=set(p for e in edges for p in e)
    def score(e):
        (x,y),(a,b)=e
        dx,dy=(a-x)*ux+(b-y)*vx,(a-x)*uy+(b-y)*vy
        scale=math.hypot(ux,uy)/math.hypot(dx,dy)
        # A strip parallel to the segment, with allowance for pen and grid variation.
        # Sample seven positions over the central 60% of the segment.
        best=0
        for offset in range(-12,13,3):
            score=255
            for t in (0.20,0.30,0.40,0.50,0.60,0.70,0.80):
                u,v=ox+x*ux+y*vx+t*dx,oy+x*uy+y*vy+t*dy
                strength=sum(255-raw[round(v+d*scale*dx)*w+round(u-d*scale*dy)] for d in ((offset+j)/100 for j in (-10,-5,0,5,10)))/5
                score=min(score,strength)
                if score<=best:break
            best=max(best,score)
        return best
    lo=min(y for x,y in coords);hi=max(y for x,y in coords)
    probe={edge((x,y),(x+a,y+b)) for x in range(n+1) for y in range(lo,1+hi)
          for a,b in [(1,0),(0,1),(1,1),(1,-1)] if 0<=x+a<=n and lo<=y+b<=(n if kind=='N' else n//2)}
    assert edges <= probe
    yes=sorted((score(e),e) for e in edges)
    no=sorted(((score(e),e) for e in probe-edges), reverse=True)
    threshold=100
    hits=sum(s>=threshold for s,e in yes)
    extra=[e for s,e in no if s>=threshold]
    print(f'poltp0{i} at round {n} | model {hits}/{len(yes)} | other {len(extra)}/{len(no)} | min model score {yes[0][0]:.1f}')
    if extra: print('Other high-scoring positions',extra)
if __name__=='__main__':
    for i in cfg:measure(i,Path(sys.argv[1]))
