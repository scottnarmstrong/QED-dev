"""Own d-dimensional Dirac algebra at a fixed rational d. Basis vectors: 0 p, 1 k1, 2 k2, 3 r. Strings: tuples of ints (slashed basis vectors)
and str (Lorentz indices, each occurring twice). Scalars: dict exponent-tuple -> fmpq over the 8 dot products
v0=p.k1 v1=p.k2 v2=k1.k1 v3=k1.k2 v4=k2.k2 v5=r.k1 v6=r.k2 v7=r.r   (p.p = 1, p.r = 0)."""
from flint import fmpq
from functools import lru_cache
NV=8; Z0=(0,)*NV
D=None
def setd(d):
    global D; D=d; tr.cache_clear(); contract.cache_clear()
_IDX={(0,1):0,(0,2):1,(1,1):2,(1,2):3,(2,2):4,(1,3):5,(2,3):6,(3,3):7}
def dot(i,j):
    if i>j: i,j=j,i
    if (i,j)==(0,0): return {Z0:fmpq(1)}
    if (i,j)==(0,3): return {}
    e=[0]*NV; e[_IDX[(i,j)]]=1; return {tuple(e):fmpq(1)}
def padd(a,b,c=1):
    for m,v in b.items():
        w=a.get(m,0)+c*v
        if w: a[m]=w
        elif m in a: del a[m]
    return a
def pmul(a,b):
    r={}
    for m1,c1 in a.items():
        for m2,c2 in b.items():
            m=tuple(x+y for x,y in zip(m1,m2)); w=r.get(m,0)+c1*c2
            if w: r[m]=w
            else: r.pop(m,None)
    return r
def simp(s):
    """remove adjacent equal slashed vectors: a a = a.a ; returns (scalar poly, string)"""
    sc={Z0:fmpq(1)}; s=list(s); i=0
    while i<len(s)-1:
        if isinstance(s[i],int) and s[i]==s[i+1]:
            sc=pmul(sc,dot(s[i],s[i])); del s[i:i+2]; i=max(i-1,0)
            if not sc: return {},()
        else: i+=1
    return sc,tuple(s)
@lru_cache(None)
def tr(s):
    n=len(s)
    if n==0: return ((Z0,fmpq(4)),)
    if n%2: return ()
    acc={}; a=s[0]
    for k in range(1,n):
        dp=dot(a,s[k])
        if not dp: continue
        sg=1 if k%2 else -1
        sc,rest=simp(s[1:k]+s[k+1:])
        if not sc: continue
        t=dict(tr(rest))
        padd(acc,pmul(pmul(dp,sc),t),sg)
    return tuple(acc.items())
def C(S):
    if not S: return [(D,())]
    X=S[0]; rest=S[1:]; out=[(fmpq(2),rest+(X,))]
    for c,s in C(rest): out.append((-c,(X,)+s))
    return out
@lru_cache(None)
def contract(s):
    for i,x in enumerate(s):
        if isinstance(x,str):
            j=s.index(x,i+1); res={}
            for c,m in C(s[i+1:j]):
                for m2,c2 in contract(s[:i]+m+s[j+1:]):
                    w=res.get(m2,0)+c*c2
                    if w: res[m2]=w
                    else: res.pop(m2,None)
            return tuple(res.items())
    return ((s,fmpq(1)),)
def trace(s):
    """full trace of a string with indices: scalar poly"""
    acc={}
    for m,c in contract(tuple(s)):
        sc,m2=simp(m)
        if sc: padd(acc,pmul(sc,dict(tr(m2))),c)
    return acc
