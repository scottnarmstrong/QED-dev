"""Rational reconstruction of a univariate function from its values modulo a prime."""
from kernel_closure import *
from flint import nmod_poly
def ratrec(xs,ys):
    M=nmod_poly([1],p);P=nmod_poly([0],p)
    for x,y in zip(xs,ys):
        c=(y-int(P(x)))*inv(int(M(x)))%p; P+=M*nmod_poly([c],p); M*=nmod_poly([-x,1],p)
    r0,r1,t0,t1=M,P,nmod_poly([0],p),nmod_poly([1],p); best=None
    while True:
        d=max(r1.degree(),0)+t1.degree()
        if best is None or d<best[0]: best=(d,r1,t1)
        if r1.degree()<0: break
        q=r0//r1; r0,r1=r1,r0-q*r1; t0,t1=t1,t0-q*t1
    d,n,t=best; c=nmod_poly([inv(int(t.leading_coefficient()))],p); return n*c,t*c,d
def small(c):
    c=int(c)
    for q in range(1,2000):
        x=c*q%p
        if x>p//2: x-=p
        if abs(x)<10**8: return f'{x}/{q}' if q>1 else str(x)
    return '?'
fs=lambda P:'*'.join([small(P.leading_coefficient())]+['('+' '.join(small(c) for c in reversed(f.coeffs()))+')'+('^%d'%e if e>1 else '') for f,e in P.factor()[1]]) if P.degree()>=0 else '0'
cs=certs(6,1,2,1)
def sample(K,L): return closure(Ctx(K,L,N=50),cs,False)
