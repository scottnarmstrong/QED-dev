"""Heavy (Pauli-Villars) region of the quenched electron line to two loops, d symbolic. Massless electrons, external p and m to first order.
Sigma-type graphs by explicit Dirac strings: W (kslash), Q (mass), V (vertex gamma^mu at zero momenta, each graph separately). Euclidean, {g,g}=2delta, S=1/(i kslash+m)."""
import sympy as sp, itertools
from functools import lru_cache
d=sp.Symbol('d')
# ---- traces of strings of vector symbols and contracted indices
@lru_cache(None)
def tr(s):
    """s: tuple of tokens; ints = contracted Lorentz index (appearing twice), strings = vectors. returns dict{sorted tuple of dot products: poly in d}"""
    if len(s)==0: return {():sp.Integer(1)}
    if len(s)%2: return {}
    for i in range(len(s)):            # adjacent equal tokens
        j=(i+1)%len(s)
        if s[i]==s[j] and i!=j:
            r=tr(tuple(s[k] for k in range(len(s)) if k not in(i,j)))
            if isinstance(s[i],int): return {k:sp.expand(v*d) for k,v in r.items()}
            return add_(r,(s[i],s[i]))
    # anticommute closest equal pair together
    best=None
    for i in range(len(s)):
        for j in range(i+1,len(s)):
            if s[i]==s[j] and (best is None or j-i<best[1]-best[0]): best=(i,j)
    if best is None:                   # all distinct: move first through
        out={}
        for j in range(1,len(s)):
            r=add_(tr(s[1:j]+s[j+1:]),(s[0],s[j]))
            for k,v in r.items(): out[k]=out.get(k,0)+(-1)**(j-1)*v
        return out
    i,j=best; a,b=s[j-1],s[j]; out={}
    # ... a b ... = 2 a.b - b a
    r0=s[:j-1]+s[j+1:]
    if isinstance(b,int): r=tr(tuple(a if q==b else q for q in r0))     # delta_{a b}: replace remaining index b by a
    elif isinstance(a,int): r=tr(tuple(b if q==a else q for q in r0))
    else: r=add_(tr(r0),(a,b))
    for k,v in r.items(): out[k]=out.get(k,0)+2*v
    for k,v in tr(s[:j-1]+(b,a)+s[j+1:]).items(): out[k]=out.get(k,0)-v
    return {k:sp.expand(v) for k,v in out.items() if sp.expand(v)!=0}
def add_(r,p):
    p=tuple(sorted(p)); return {tuple(sorted(k+(p,))):v for k,v in r.items()}
G=sp.gamma
def T1(a,b):           # int d^dk/pi^(d/2) 1/(k^2)^b (k^2+1)^a
    if a<=0: return sp.Integer(0)
    return G(d/2-b)*G(a+b-d/2)/(G(d/2)*G(a))
def vac(m1,m2,a,b,c):  # lines k (mass m1), l (mass m2), k-l massless; Gamma formulas
    if m1 and m2:
        if a<=0 or b<=0:
            return None
        return G(a+c-d/2)*G(b+c-d/2)*G(d/2-c)*G(a+b+c-d)/(G(a)*G(b)*G(d/2)*G(a+b+2*c-d))
    if not m1 and not m2: return sp.Integer(0)
    if m2: a,b=b,a     # massive power a ; massless b,c
    if a<=0 or b<=0 or c<=0: return sp.Integer(0)
    return G(d/2-b)*G(d/2-c)*G(b+c-d/2)*G(a+b+c-d)/(G(a)*G(b)*G(c)*G(d/2))
