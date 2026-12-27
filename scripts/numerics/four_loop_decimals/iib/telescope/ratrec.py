"""Rational reconstruction of functions and numbers."""
from flint import nmod_poly
import os
p=int(os.environ.get("PRIME",str((1<<61)-1)))
class RR:
    """rational function reconstruction from values at the points us (last 6 = check)"""
    def __init__(S,us):
        S.us=us;n=S.n=len(us)-6;M=nmod_poly([1],p)
        for u in us[:n]:M=M*nmod_poly([-u%p,1],p)
        S.M=M;d=M.derivative();S.W=[pow(int(d(u)),-1,p) for u in us[:n]];S.B=[M//nmod_poly([-u%p,1],p) for u in us[:n]]
    def __call__(S,vals):
        if not any(vals):return None
        n=S.n;f=nmod_poly([],p)
        for v,w,b in zip(vals[:n],S.W,S.B):
            if v:f=f+b*nmod_poly([v*w%p],p)
        a0,a1,t0,t1=S.M,f,nmod_poly([],p),nmod_poly([1],p);best=None
        while True:
            d=max(a1.degree(),0)+t1.degree()
            if best is None or d<best[0]:best=(d,a1,t1)
            if not a1 or a1.degree()<=0:break
            q=a0//a1;a0,a1=a1,a0-q*a1;t0,t1=t1,t0-q*t1
        d,N,D=best;g=N.gcd(D);N=N//g;D=D//g;lc=nmod_poly([pow(int(D[D.degree()]),-1,p)],p);N=N*lc;D=D*lc
        assert all(int(N(u))==v*int(D(u))%p for u,v in zip(S.us[n:],vals[n:])),('reconstruction failed',d,n)
        return N,D
def lift(c):
    """residue -> small fraction"""
    from fractions import Fraction
    a0,a1,b0,b1=p,int(c)%p,0,1
    while a1*a1*2>p:
        q=a0//a1;a0,a1=a1,a0-q*a1;b0,b1=b1,b0-q*b1
    f=Fraction(a1,b1);return f
def facs(D):
    out={}
    for f,e in D.factor()[1]:out[tuple(int(c) if int(c)<p//2 else int(c)-p for c in f)]=e
    return out
from math import lcm,gcd
from fractions import Fraction
LCM=2**11*3**7*5
def liftpair(N,D):
    """(N,D) mod p, D monic -> integer D, N with denominators dividing LCM; asserts that the numerators are far below p"""
    d=[lift(c) for c in D];L=1
    for a in d:L=lcm(L,a.denominator)
    assert max([abs(a.numerator) for a in d]+[L])<2**29,'D'
    d=[int(a*L) for a in d];n=[]
    for c in N:
        x=int(c)*L%p*LCM%p;x=x if x<p//2 else x-p;n.append(Fraction(x,LCM))
    m=max([abs(a.numerator) for a in n]+[0]);return n,[Fraction(a) for a in d],m
