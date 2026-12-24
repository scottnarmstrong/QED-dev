"""Merged f3h density at fixed k=k1: P(d,w1,x1,w2,x2,D0,D3), after the inner Gaussian means."""
import sys
from functools import lru_cache
from flint import fmpq_mpoly_ctx, Ordering, fmpq
from data import target,remainder,completion
ctx=fmpq_mpoly_ctx.get(('d','w1','x1','w2','x2','D0','D3','A','B','C'),Ordering.lex)
d,w1,x1,w2,x2,D0,D3,A,B,C=ctx.gens()   # A=k2^2, B=(k2+q)^2+1, C=(k2+k1)^2
one=ctx.constant(1); zero=ctx.constant(0); h=fmpq(1,2)
q2=D3-1; k2=D0; qk=(D0+D3)*h
class Block:
    """E over l = -x q + xi, <xi xi>=w/2, of l^2^a ((l+q)^2+1)^b (l+v)^2^c ... ; exts v[0]=q"""
    def __init__(s,w,x,gram):
        s.w,s.x,s.g,s.n=w,x,gram,len(gram); s.m={}; s.vv={}
    def dot(s,vec,j): return sum((vec[i]*s.g[i][j] for i in range(s.n)),zero)
    def M(s,a,b):              # b tuple of powers of (l+v_i)^2 + mass(i==0)
        k=(a,b)
        if k in s.m: return s.m[k]
        i=next((i for i in range(s.n) if b[i]),None)
        if i is not None:
            b1=b[:i]+(b[i]-1,)+b[i+1:]
            r=s.M(a+1,b1)+2*s.dot(s.V(a,b1),i)+(s.g[i][i]+(1 if i==0 else 0))*s.M(a,b1)
        elif a==0: r=one
        else:
            a1=a-1  # E[l.l f], f=l^2^a1
            r=-s.x*s.dot(s.V(a1,b),0)+s.w*h*(d*s.M(a1,b)+2*a1*s.M(a1,b))
        s.m[k]=r; return r
    def V(s,a,b):
        k=(a,b)
        if k in s.vv: return s.vv[k]
        r=[zero]*s.n; r[0]=-s.x*s.M(a,b)
        if a:
            v=s.V(a-1,b); r=[r[j]+s.w*a*v[j] for j in range(s.n)]
        for i in range(s.n):
            if b[i]:
                b1=b[:i]+(b[i]-1,)+b[i+1:]; v=s.V(a,b1); m=s.M(a,b1)
                r=[r[j]+s.w*b[i]*(v[j]+(m if j==i else 0)) for j in range(s.n)]
        s.vv[k]=r; return r
g1=[[q2,qk],[qk,k2]]
kq=(B-1-A-q2)*h; kk=(C-A-k2)*h
g2=[[q2,qk,kq],[qk,k2,kk],[kq,kk,A]]
b1=Block(w1,x1,g1); b2=Block(w2,x2,g2)
def reduce1(p):
    r=zero
    for e,c in p.terms():
        mon=ctx.from_dict({tuple(e[:7])+(0,0,0):c})
        r+=mon*b1.M(e[7],(e[8],e[9]))
    return r
def density(labels,nu=(1,1,1,4,2,2),sgn=1,dv=None):
    # group by the k3-block content
    g={}
    for t,c in labels:
        n=[nu[i]-t[i] for i in range(6)]+[-t[i] for i in range(6,9)]
        assert min(n)>=0,(t,n)
        cf=sum((ci*d**i for i,ci in enumerate(c)),zero)*sgn**(sum(t)%2)
        # photon2=k3 (line2), electron5; line7=(k1+k3)^2, line8=(k2+k3)^2
        key=(n[2],n[5],n[7],n[8])
        g[key]=g.get(key,zero)+cf*D0**n[0]*D3**n[3]*A**n[1]*B**n[4]*C**n[6]
    r=zero
    for (a,b,c,e),co in g.items(): r+=reduce1(co*b2.M(a,(b,c,e)))
    return r
def at(p,**kw):
    names=ctx.names(); m={n:ctx.gen(i) for i,n in enumerate(names)}; m.update(kw)
    return p.compose(*[m[n] if not isinstance(m[n],int) else ctx.constant(m[n]) for n in names],ctx=ctx)
