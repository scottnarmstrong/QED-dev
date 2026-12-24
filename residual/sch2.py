"""Vertex block of f2a: K-face constant v(d) and its scheme difference, ratio to the pole, compared with the SE graph row."""
import pickle, sympy as sp
d,e,xg=sp.symbols('d e xg',positive=True)
for f,blk,rest in (('lead2a_3.pkl',(1,3,4),(0,2)),('lead2a_2.pkl',(0,2,3),(1,4))):
    q,mm,g,nu,L=pickle.load(open(f,'rb')); N={}
    for k,(a,b) in q[0].items():
        bm=tuple(k[1+i] for i in blk); rm=tuple(k[1+i] for i in rest); N.setdefault(bm,{}); N[bm][rm]=N[bm].get(rm,0)+sp.Rational(a,b)*d**k[0]
    keys=sorted({r for v in N.values() for r in v}); ref=next(iter(N)); R0=N[ref]
    lam={}
    for bm,v in N.items():
        rat={sp.simplify(v.get(r,0)/R0[r]) if R0.get(r,0)!=0 else None for r in keys}; ok=all((v.get(r,0)==0)==(R0.get(r,0)==0) for r in keys)
        assert ok and len(rat)==1,(bm,rat); lam[bm]=rat.pop()
    gi=[nu[i]-1 for i in blk]   # alpha^(nu-1)
    def dirichlet(n,eps):   # int over simplex x0^n0 x1^n1 x2^n2 (1-x0)^(-2eps), x0=photon
        n0,n1,n2=n; return sp.gamma(n1+1)*sp.gamma(n2+1)/sp.gamma(n1+n2+2)*sp.gamma(n0+1)*sp.gamma(n1+n2+2-2*eps)/sp.gamma(n0+n1+n2+3-2*eps)
    def mlog(n):  # int mono * log x0
        n0,n1,n2=n; t=sp.Symbol('t',positive=True); return sp.gamma(n1+1)*sp.gamma(n2+1)/sp.gamma(n1+n2+2)*sp.integrate(t**n0*(1-t)**(n1+n2+1)*sp.log(t),(t,0,1))
    ph=[i for i,b in enumerate(blk) if b in (0,1)][0]; order=[ph]+[i for i in range(3) if i!=ph]
    tot=0; dfin=0; mfin=0
    for bm,l in lam.items():
        n=tuple(bm[i]+gi[i] for i in order); dv=l.subs(d,4-2*e)*dirichlet(n,e)
        tot+=l.subs(d,4)*dirichlet(n,0); dfin+=sp.diff(dv,e).subs(e,0); mfin+=l.subs(d,4)*(mlog(n))
    v4=sp.nsimplify(sp.simplify(tot)); dl=sp.nsimplify(sp.simplify(dfin-mfin-0))
    # common part -2 l int log(1-x0) appears in both: DR has it via (1-x0)^(-2e), model via -2log(1-x0): include in model
    mc=0
    for bm,l in lam.items():
        n=tuple(bm[i]+gi[i] for i in order); t=sp.Symbol('t',positive=True); mc+=l.subs(d,4)*sp.gamma(n[1]+1)*sp.gamma(n[2]+1)/sp.gamma(n[1]+n[2]+2)*sp.integrate(t**n[0]*(1-t)**(n[1]+n[2]+1)*(-2*sp.log(1-t)),(t,0,1))
    delta=sp.nsimplify(sp.simplify(dfin-mfin-mc))
    print(f,'block',blk,'rank 1 with d-dependent ratios: True; pole weight v(4)=',v4,' scheme difference',delta,' ratio',sp.nsimplify(delta/v4))
print('SE block of f2b: graph row ratio = (1/2)/(-1) = -1/2 ; mass row (5/2)/3 = 5/6 = m1 ratio (5/2)/3')
from res2 import P1
from dens import dS
N1={}
for k,c in P1.N.items(): N1[(k[1],k[2])]=N1.get((k[1],k[2]),0)+sp.Rational(int(c.numerator),int(c.denominator))*dS**k[0]
N1={k:v.subs(dS,d) for k,v in N1.items()}
print('F2_1 density numerator nu',P1.nu,'mm',P1.mm,'g',P1.g,'terms',len(N1))
for f,blk,rest in (('lead2a_3.pkl',(1,3,4),(0,2)),('lead2a_2.pkl',(0,2,3),(1,4))):
    q,mm,g,nu,L=pickle.load(open(f,'rb')); N={}
    for k,(a,b) in q[0].items():
        bm=tuple(k[1+i] for i in blk); rm=tuple(k[1+i] for i in rest); N.setdefault(bm,{}); N[bm][rm]=N[bm].get(rm,0)+sp.Rational(a,b)*d**k[0]
    R0=N[next(iter(N))]
    rat={sp.factor(sp.simplify(R0.get(r,0)/N1[r])) if N1.get(r,0)!=0 else ('x',R0.get(r,0)) for r in set(R0)|set(N1)}
    print(f,'rest / F2_1 numerator:',rat)
