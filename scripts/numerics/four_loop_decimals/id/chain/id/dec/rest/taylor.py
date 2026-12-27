"""Taylor coefficients at s = 0 of the bare loops as exact rational functions of d (taylor.json)."""
import store
import sys,os,time,json; sys.dont_write_bytecode=True
A_='@W@/id/ibp3'; os.chdir(A_); sys.path.insert(0,A_)
import system
from system import *
import flint as fl
Pz=fl.fmpz_poly
class Fq:
    __slots__=('n','m')
    def __init__(z,n,m=None,red=True):
        if m is None: m=Pz([1])
        if red:
            g=n.gcd(m) if n else m
            if g!=1: n=n//g; m=m//g
            if m[m.degree()]<0: n=-n; m=-m
        z.n=n; z.m=m
    @staticmethod
    def c(x):
        if isinstance(x,Fq): return x
        x=fl.fmpq(x); return Fq(Pz([x.p]),Pz([x.q]))
    def __add__(a,b): b=Fq.c(b); return Fq(a.n*b.m+b.n*a.m,a.m*b.m)
    __radd__=__add__
    def __neg__(a): return Fq(-a.n,a.m,False)
    def __sub__(a,b): return a+(-Fq.c(b))
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b): b=Fq.c(b); return Fq(a.n*b.n,a.m*b.m)
    __rmul__=__mul__
    def __truediv__(a,b): b=Fq.c(b); assert b.n; return Fq(a.n*b.m,a.m*b.n)
    def __rtruediv__(a,b): return Fq.c(b)/a
    def __pow__(a,k): return Fq(a.n**k,a.m**k,False) if k>=0 else Fq.c(1)/a**(-k)
    def __bool__(a): return bool(a.n)
def det(A):
    A=[r[:] for r in A]; o=Fq.c(1); n=len(A)
    for c in range(n):
        p=next((r for r in range(c,n) if A[r][c]),None)
        if p is None: return Fq.c(0)
        if p!=c: A[c],A[p]=A[p],A[c]; o=-o
        o=o*A[c][c]
        for r in range(c+1,n):
            if A[r][c]: f=A[r][c]/A[c][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return o
system.det=lambda A:det([[Fq.c(x) for x in r] for r in A])
if __name__=='__main__':
    t0=time.time(); E=Fq(Pz([0,1])); out={}; tab={}
    for L in (1,2,3):
        for k in ((0,) if L<3 else (0,2,7)):
            ts,p,Z=series(L,9,E,{j:Fq.c(int(j==k)) for j in (0,2,7)}); out[L,k]=(p,ts); tab[L,k]={i:v for i,v in Z.items() if i}
            print('L',L,'unit',k,'power of e taken out',p,[(n,t.n.degree() if t.n else -1,t.m.degree(),max([abs(int(c)).bit_length() for q in (t.n,t.m) for c in q.coeffs()]),str(t.m.factor())[:200] if n==4 else '') for n,t in enumerate(map(Fq.c,ts))],'%.0fs'%(time.time()-t0),flush=True)
            sz=[(x.n.degree(),max([abs(int(c)).bit_length() for q in (x.n,x.m) for c in q.coeffs()]+[0])) for v in tab[L,k].values() for x in map(Fq.c,v) if x.n]
            print('   table of the masters: entries',len(sz),'degree <=',max(a for a,b in sz),'bits <=',max(b for a,b in sz),flush=True)
    sys.path.insert(0,A_); G={L:system.grad(L)[0] for L in (1,2,3)}
    pj=lambda x:[[str(int(c)) for c in Fq.c(x).n.coeffs()],[str(int(c)) for c in Fq.c(x).m.coeffs()]]
    V={0:'V0',2:'V2',7:'V7'}
    json.dump(dict(about="H_L(s) = sum_n s^n sum_V e^(-p) num/den * V ; e=(4-d)/2, polynomials in e by increasing power; V = vacuum integral / tadpole^L (V0=1); masters: coeff = expansion of e^scale[0] * s^scale[1] * (label / tadpole^L).",
     loops={str(L):dict(p=int(out[L,0][0]),coeff={V[k]:[pj(t) for t in out[L,k][1]] for (l,k) in out if l==L}) for L in (1,2,3)},
     masters=[dict(loops=L,V=V[k],label=[i[0],list(i[1])],scale=[int(G[L][i][0]),int(G[L][i][1])],coeff=[pj(t) for t in v]) for (L,k),t_ in tab.items() for i,v in t_.items()]),open('@W@/id/dec/rest/taylor.json','w'),separators=(',',':'))
