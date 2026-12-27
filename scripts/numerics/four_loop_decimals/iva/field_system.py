"""The linear system, modulo the prime 2^61-1, for the vector fields of the reduction certificates
(total derivatives on the triangle). Writes no Lean file."""
import random
import electron_forms as forms
from flint import nmod, nmod_mat
p=2**61-1
N=lambda v:nmod(v,p)
# bivariate polys as dict
def add(P,Q,c=1):
    R=dict(P)
    for k,v in Q.items(): R[k]=R.get(k,N(0))+N(c)*v
    return R
def mul(P,Q):
    R={}
    for (i,j),v in P.items():
        for (k,l),w in Q.items(): R[i+k,j+l]=R.get((i+k,j+l),N(0))+v*w
    return R
class Pol:
    def __init__(s,d): s.d=d
    def _c(o): return o if isinstance(o,Pol) else Pol({(0,0):N(o) if isinstance(o,int) else o})
    def __add__(s,o): return Pol(add(s.d,Pol._c(o).d))
    __radd__=__add__
    def __neg__(s): return Pol({k:-v for k,v in s.d.items()})
    def __sub__(s,o): return s+(-Pol._c(o))
    def __rsub__(s,o): return Pol._c(o)-s
    def __mul__(s,o): return Pol(mul(s.d,Pol._c(o).d))
    __rmul__=__mul__
    def __pow__(s,n):
        r=Pol._c(1)
        for _ in range(n): r=r*s
        return r
X=Pol({(1,0):N(1)});Y=Pol({(0,1):N(1)});Z=1-X-Y
class Frac:  # num / (scalar * D^n): scalars are nmod, D symbolic power
    pass
class DD:
    """element sum_n P_n D^-n, n<=3"""
    def __init__(s,t): s.t=t
    @staticmethod
    def c(o): return o if isinstance(o,DD) else DD({0:Pol._c(o)})
    def __add__(s,o):
        r=dict(s.t)
        for n,P in DD.c(o).t.items(): r[n]=r[n]+P if n in r else P
        return DD(r)
    __radd__=__add__
    def __neg__(s): return DD({n:-P for n,P in s.t.items()})
    def __sub__(s,o): return s+(-DD.c(o))
    def __rsub__(s,o): return DD.c(o)-s
    def __mul__(s,o):
        r={}
        for n,P in s.t.items():
            for m,Q in DD.c(o).t.items(): r[n+m]=r[n+m]+P*Q if n+m in r else P*Q
        return DD(r)
    __rmul__=__mul__
    def __pow__(s,n):
        r=DD.c(1)
        for _ in range(n): r=r*s
        return r
    def __truediv__(s,o):
        if isinstance(o,DD):  # scalar times power of D: encoded as {n:scalar} n negative
            (n,P),=o.t.items(); (k,v),=P.d.items(); assert k==(0,0)
            return DD({m-n:Q*(1/v) for m,Q in s.t.items()})
        return DD({m:Q*(1/N(o) if isinstance(o,int) else 1/o) for m,Q in s.t.items()})
Dsym=DD({-1:Pol._c(1)})
def loop(s1,s2,s3,x,y): return forms.loopStd(s1,s2,s3,DD.c(x),DD.c(y),Dsym)
def lin(co,L):
    r=DD({})
    for c,l in zip(co,L):
        if isinstance(c,int) and c==0: continue
        r=r+l*c
    return r
def F(kind,a,b,c):
    """common D = 1+c xy+a xz+b yz; pairs: a<->(x,z), b<->(y,z), c<->(x,y). order (s1,s2,s3) has s3 x'y'+s1 x'z'+s2 y'z'"""
    corner={frozenset('ab'):Z,frozenset('ac'):X,frozenset('bc'):Y}
    val={'a':a,'b':b,'c':c}
    def L(o): # x' is the corner shared by s3,s1 ; y' shared by s3,s2
        return loop(*(val[i] for i in o),corner[frozenset((o[2],o[0]))],corner[frozenset((o[2],o[1]))])
    g=lambda o:(val[o[0]]+val[o[1]]-val[o[2]])*N(pow(2,-1,p))
    def C(f,o): return f(val[o[0]],val[o[1]],g(o))
    if kind=='S': return lin(C(forms.certA,'abc'),L('abc'))+lin(C(forms.certA,'acb'),L('acb'))+lin(C(forms.certB,'bac'),L('bac'))+lin(C(forms.certB,'cab'),L('cab'))
    if kind=='R':
        r=DD({})
        for o in ('abc','acb','bac','bca','cab','cba'): r=r+lin(C(forms.certO,o),L(o))
        return r
    if kind=='T': # angle term of b,c ... photons a,b outer, c third
        r=DD({})
        for o in ('abc','bac'):
            s1,s2=val[o[0]],val[o[1]]
            co=[x-2*s2*u-2*s1*v-s1*s2*w for x,u,v,w in zip(C(forms.certX,o),C(forms.certA,o),C(forms.certB,o),C(forms.certO,o))]
            r=r+lin(co,L(o))
        return r
def Dp(a,b,c): return 1+c*X*Y+a*X*Z+b*Y*Z
def d(P,i): 
    r={}
    for k,v in P.d.items():
        if k[i]: q=list(k);q[i]-=1;r[tuple(q)]=r.get(tuple(q),N(0))+v*N(k[i])
    return Pol(r)
def numer(F_,D):
    r=Pol({})
    for n,P in F_.t.items(): r=r+P*D**(3-n)
    return r
def sub1(P,fx,fy): # substitute univariate polys (lists) -> list
    out={}
    def pm(A,B):
        R=[N(0)]*(len(A)+len(B)-1)
        for i,u in enumerate(A):
            for j,v in enumerate(B): R[i+j]+=u*v
        return R
    px=[[N(1)]];py=[[N(1)]]
    for _ in range(12): px.append(pm(px[-1],fx));py.append(pm(py[-1],fy))
    for (i,j),v in P.d.items():
        for k,w in enumerate(pm(px[i],py[j])): out[k]=out.get(k,N(0))+v*w
    return out
o,zr,m1=N(1),N(0),N(-1)
def even(P1): # P(t)+P(1-t) for dict poly in t
    r=dict(P1); 
    P=Pol({(k,0):v for k,v in P1.items()})
    for k,v in sub1(P,[o,m1],[zr]).items(): r[k]=r.get(k,N(0))+v
    return r
def fluxes(Vx,Vy):
    return [even(sub1(Vx,[zr],[zr,o])),even(sub1(Vy,[zr,o],[zr])),even(sub1(Vx+Vy,[zr,o],[o,m1]))]
def masters(D):
    Dx,Dy=d(D,0),d(D,1)
    rad=lambda x0,y0: 2*D*D-D*((X-x0)*Dx+(Y-y0)*Dy)
    return [D*D,rad(0,1),rad(1,0),rad(0,0),2*D*D*D]
def system(kind,abc,deg,mono=None):
    a,b,c=map(N,abc); D=Dp(a,b,c); Dx,Dy=d(D,0),d(D,1)
    ms=[(i,j) for t in range(deg+1) for i in range(t,-1,-1) for j in (t-i,)]
    cols=[];names=[]
    def col(Nn,fl):
        r={('p',)+k:v for k,v in Nn.d.items()}
        for e,f in enumerate(fl):
            for k,v in f.items(): r['e',e,k]=v
        return r
    for comp in (0,1):
        for m in ms:
            V=Pol({m:N(1)}); W=[Pol({}),Pol({})]; W[comp]=V
            cols.append(col(D*(d(V,comp))-2*(Dx,Dy)[comp]*V,fluxes(*W)));names.append((comp,)+m)
    for k,Mm in enumerate(masters(D)): cols.append(col(Mm,[]));names.append(('M',k))
    rhs=col(numer(F(kind,a,b,c),D),[])
    return cols,names,rhs
def solve(cols,rhs):
    rows=sorted({k for c in cols+[rhs] for k in c},key=str)
    A=nmod_mat(len(rows),len(cols)+1,[int(c.get(k,N(0))) for k in rows for c in cols+[rhs]],p)
    R,rk=A.rref(); piv=[]
    for i in range(rk):
        j=next(j for j in range(len(cols)+1) if int(R[i,j])!=0); piv.append(j)
    return R,rk,piv,len(rows)
