from cost import *
from flint import fmpq_poly
fromP=lambda P:{tuple(map(int,e)):int(c.p) for e,c in P.to_dict().items()}
def content(D):
    r={}
    for m,v in D.items(): r.setdefault(m[:9],{})[m[9]]=v
    g=None
    for p in r.values():
        q=fmpq_poly([p.get(i,0) for i in range(max(p)+1)]); g=q if g is None else g.gcd(q)
        if g.degree()==0: break
    return g.factor()[1] if g.degree()>0 else 1
def info(nm,D): print('%-34s terms %6d  monomials %5d  deg d %2d  common factor %s'%(nm,len(D),len({m[:9] for m in D}),max(m[9] for m in D),content(D)),flush=True)
