import sys
sys.path.insert(0,'QED-he6/plans/f3jcoef')
from lower import Graph
import trace2b as T2
from flint import fmpq_mpoly_ctx,Ordering,fmpq
g=Graph(2,[(0,),(0,1),(0,)],[0,1,1,0]); N=g.run('p')
R=T2.R; d,D1,D2,D3,D4,D5=R.gens()
# s00=D1, s11=D2, s0p=(D1-D3)/2, s01=(D5-D1-D2)/2, s1p=(D1+D2+2 s01-2 s0p-D4)/2
s00=D1; s11=D2; s0p=(D1-D3)*fmpq(1,2); s01=(D5-D1-D2)*fmpq(1,2); s1p=(s00+s11+2*s01-2*s0p-D4)*fmpq(1,2)
names=g.R.names(); sub={'d':d,'s00':s00,'s01':s01,'s11':s11,'s0p':s0p,'s1p':s1p}
from collections import defaultdict
T=defaultdict(lambda:0*d)
idx={(0,):2,(0,1):3}
for key,pol in N.items():
    num=0*d
    for e,c in pol.to_dict().items():
        m=c+0*d
        for nm,x in zip(names,e): m*=sub[nm]**int(x)
        num+=m
    base=[1,1,0,0,0]
    for q in key: base[idx[q]]+=1
    for e,c in num.to_dict().items():
        T[tuple(b-int(x) for b,x in zip(base,e[1:]))]+=c*d**int(e[0])
T={k:v for k,v in T.items() if v!=0}
Rr=T2.rainbow()
print(len(T),len(Rr),'equal:',all(T.get(k,0*d)==Rr.get(k,0*d) for k in set(T)|set(Rr)))
bad=[k for k in set(T)|set(Rr) if T.get(k,0*d)!=Rr.get(k,0*d)][:3]; print(bad,[(str(T.get(k)),str(Rr.get(k))) for k in bad])
