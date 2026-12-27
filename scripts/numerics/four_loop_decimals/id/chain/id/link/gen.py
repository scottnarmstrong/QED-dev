"""Trace tables of the words as text (tables.txt, se.txt)."""
import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'../ibp3')
from trace import tr,words,route
ev=lambda c: c if isinstance(c,int) else sum(int(v)*4**int(k[0]) for k,v in c.to_dict().items())
out=[]
for L in (1,2,3):
    W=list(words(L)); out.append(f"{L} {len(W)}")
    for w in W:
        E=route(w)[:2*L]
        T=tr(w)
        out.append(' '.join(map(str,w)))
        for m,v in E: out.append(' '.join(map(str,v)))
        out.append(str(len(T)))
        for c,P in T:
            c=ev(c)
            out.append(f"{c} {len(P)} "+' '.join(f"{a-10} {b-10}" for a,b in P))
open('tables.txt','w').write('\n'.join(out)+'\n')
out=[]
for w,rows in (((1,1),((1,0,1),(0,0,1))),((1,2,2,1),((1,0,1),(1,1,1),(1,0,1),(0,0,1))),((1,2,1,2),((1,0,1),(1,1,1),(0,1,1),(0,0,1)))):
    T=tr(w); out.append(f"{len(w)}"); out+=[' '.join(map(str,r)) for r in rows]; out.append(str(len(T)))
    for c,P in T: out.append(f"{ev(c)} {len(P)} "+' '.join(f"{a-10} {b-10}" for a,b in P))
open('se.txt','w').write('\n'.join(out)+'\n')
