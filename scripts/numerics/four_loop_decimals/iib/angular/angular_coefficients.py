"""Coefficients of each graph on the basic angular averages, reconstructed from values modulo a prime. Writes angcoef.pkl."""
import sys; sys.dont_write_bytecode=True
import pickle, random, itertools, sys
from fractions import Fraction as F
import reduction as red1
from reduction import *
MAST=[(0,0,0),(0,0,1),(0,0,2),(-1,0,1),(0,-1,1)]
def wt(n):
    pos=[x for x in n if x>0]; neg=[-x for x in n if x<0]
    if n in MAST: return (0,(),MAST.index(n),0,n)
    return (len(pos),tuple(x>0 for x in n),sum(pos)+sum(neg),sum(neg),n)
red1.weight=wt
from flint import nmod_poly, nmod_mat, fmpq_mpoly_ctx, Ordering
rows0=[(op,n,rel(op,*n)) for n in seeds(-2,2,4,2) for op in OPS]; rows0=[r for r in rows0 if r[2]]
T={g:target(g) for g in ('cross','corner','ladder','self')}
def at(sv,tv):
    rows=[{k:v for k,v in ((m,ev(d,sv,tv)) for m,d in r.items()) if v} for _,_,r in rows0]
    piv=red1.eliminate(rows); return {g:red1.reduce({m:ev(d,sv,tv) for m,d in T[g].items()},piv) for g in T}
def ratrec1(xs,ys):  # rational interpolation mod p -> num,den nmod_poly
    P=nmod_poly([1],p); I=nmod_poly([0],p); xpoly=nmod_poly([0,1],p)
    for x,y in zip(xs,ys):
        d=(y-int(I(x)))%p; I=I+P*int(d*pow(int(P(x)),-1,p)%p); P=P*(xpoly-x)
    r0,r1=P,I; t0,t1=nmod_poly([0],p),nmod_poly([1],p); n=len(xs)
    while r1.degree()>=n//2: q=r0//r1; r0,r1=r1,r0-q*r1; t0,t1=t1,t0-q*t1
    return r1,t1
def rr(x):  # integer rational reconstruction
    a,b=p,x%p; u,v=0,1
    while b>2**30: q=a//b; a,b=b,a-q*b; u,v=v,u-q*v
    return F(b,v) if v>0 else F(-b,-v)
if __name__=='__main__':
    random.seed(5); s0,t0,s1,t1=[random.randrange(p) for _ in range(4)]
    n=44; xs=list(range(3,3+n)); cache={}
    def A2(sv,tv):
        k=(sv%p,tv%p)
        if k not in cache: cache[k]=at(*k)
        return cache[k]
    line=[A2(s0+x*s1,t0+x*t1) for x in xs]; res={}
    cand={'s':(1,0,0),'t':(0,1,0),'s+4':(1,0,4),'t+4':(0,1,4),'s+t+4':(1,1,4),'s-t':(1,-1,0),'s+t':(1,1,0),'s-t+4':(1,-1,4),'s-t-4':(1,-1,-4),'s+t+2':(1,1,2)}
    for g in T:
        for m in sorted(set().union(*[l[g].keys() for l in line])):
            nu,de=ratrec1(xs,[l[g].get(m,0) for l in line]); den={}
            for nm,(a,b,c) in cand.items():
                f=nmod_poly([(a*s0+b*t0+c)%p,(a*s1+b*t1)%p],p)
                while de.degree()>0 and (de%f).degree()<0: de=de//f; den[nm]=den.get(nm,0)+1
            res[g,m]=(nu.degree(),den,de.degree()); print(g,m,'num deg',nu.degree(),den,'left',de.degree(),flush=True)
    # fit numerators (total degree D)
    out={}
    D=max(v[0] for v in res.values()); pts=[(random.randrange(p),random.randrange(p)) for _ in range((D+1)*(D+2)//2+4)]
    vals=[A2(*q) for q in pts]
    for (g,m),(dg,den,left) in res.items():
        assert left==0
        mons=[(i,j) for i in range(dg+1) for j in range(dg+1-i)]; N=len(mons)
        M=nmod_mat(N,N,[pow(a,i,p)*pow(b,j,p)%p for a,b in pts[:N] for i,j in mons],p); y=[]
        def dv(a,b):
            r=1
            for nm,e in den.items(): x=cand[nm]; r=r*pow((x[0]*a+x[1]*b+x[2])%p,e,p)%p
            return r
        rhs=nmod_mat(N,1,[vals[i][g].get(m,0)*dv(*pts[i])%p for i in range(N)],p); sol=M.solve(rhs)
        co={mons[i]:rr(int(sol[i,0])) for i in range(N)}; co={k:v for k,v in co.items() if v}
        for q in range(N,len(pts)):
            a,b=pts[q]; assert (sum(v.numerator*pow(v.denominator,-1,p)*pow(a,i,p)*pow(b,j,p) for (i,j),v in co.items())-vals[q][g].get(m,0)*dv(a,b))%p==0
        out[g,m]=(co,den)
    pickle.dump(out,open('angcoef.pkl','wb'))
    import sympy as sp
    S,U=sp.symbols('s t'); lin={'s':S,'t':U,'s+4':S+4,'t+4':U+4,'s+t+4':S+U+4,'s-t':S-U,'s+t':S+U,'s-t+4':S-U+4,'s-t-4':S-U-4,'s+t+2':S+U+2}
    for (g,m),(co,den) in out.items():
        e=sp.factor(sum(sp.Rational(v.numerator,v.denominator)*S**i*U**j for (i,j),v in co.items())/sp.prod([lin[k]**v for k,v in den.items()])); print(g,m,':',e)
