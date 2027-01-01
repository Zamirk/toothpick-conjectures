from collections import defaultdict, Counter
D=[(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]
def step(p,d):
 x,y=p; a,b=D[d%8]; return (x+a,y+b)
def edge(p,q): return tuple(sorted((p,q)))
def opp(e):
 (x,y),(a,b)=e
 return edge((x,b),(a,y)) if x!=a and y!=b else None
def gen(times=64):
 E={((0,0),(1,1)):1}
 V={(0,0):1,(1,1):1}
 F={(0,0):5,(1,1):1}
 for n in range(2,times+1):
  A=defaultdict(list)
  for p,d in F.items():
   for i in (d-1,d+1):
    q=step(p,i)
    A[edge(p,q)].append((p,i%8,q))
  G={}
  for e in A:
   if e in E or opp(e) in E or opp(e) in A: continue
   G[e]=A[e]
  heads=defaultdict(list)
  for e,ps in G.items():
   for p,i,q in ps:
    if q not in V: heads[q].append(i)
  H={q:v[0] for q,v in heads.items() if len(v)==1}
  yield n,E,V,F,A,G,H
  for e in G: E[e]=n
  for q in heads: V[q]=n
  F=H
if __name__=='__main__':
 for n,E,V,F,A,G,H in gen():
  print(n,len(F),len(A),len(G),len(H),sum(opp(e) in E for e in A),sum(opp(e) in A for e in A),sum(e in E for e in A))
  if n in [7,8,9,10,15,16,17,18,33]: print(sorted(H.items()))
