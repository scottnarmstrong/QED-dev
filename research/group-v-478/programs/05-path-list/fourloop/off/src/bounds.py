"""Finite checks behind the analytic lemmas (all at d=4, on the shell z=1, exponents may be real):
(a) identities and inequalities of the exponent at random points; (b) rate for the convergent functions, powers for the functions with a logarithm;
(c) numerators: every vector factor v.k costs (sum over a circuit c_a^2/x_a)^(1/2); linear program for the shares of the circuits."""
from q2 import *
import numpy as np
from scipy.optimize import linprog
from fam import solve_lin
from itertools import product, combinations_with_replacement as cwr
def rows(F,sec):
    """rows (weights, constant): sum w_a nu_a + const > 0 for real exponents of the lines present"""
    on=[a for a in range(F.n0) if sec>>a&1]; fl,so=F.flats(sec); R=[]
    for cl,r in fl: R.append(({a:1. for a in on if a not in cl},-2.*(F.L-r)))
    for cl,r in so: R.append(({a:-(2. if F.lines[a][2]==0 else 1.) for a in on if a in cl},4.*r))
    return on,R
def margin(R,nu): return min(sum(w*nu.get(a,0) for a,w in r.items())+c for r,c in R)
def circuits(F,on,v):
    """minimal representations of v by the loop parts of the lines"""
    C=[]
    for r in range(1,F.L+1):
        for c in combinations(on,r):
            vs=[F.lines[a][0] for a in c]
            if rank(vs)<r or rank(vs+[v])>r: continue
            if any(set(q)<=set(c) for q in C): continue
            C.append(c)
    return C
def lp(F,sec,nu,facs):
    """nu: positive exponents (dict); facs: list of (v, weight), weight 1 for a square, 1/2 for a vector. Best smallest slack; None if a line exponent cannot stay positive"""
    on,R=rows(F,sec); Cs=[circuits(F,on,v) for v,w in facs]; idx=[(i,c) for i,C in enumerate(Cs) for c in C]; n=len(idx)
    A=[];b=[]
    for r,c0 in R:
        base=sum(w*nu.get(a,0) for a,w in r.items())+c0      # base + sum theta_ic * worst(-w_a) >= t
        A.append([-min(-r.get(a,0.) for a in c) for i,c in idx]+[1.]); b.append(base)
    for a in on: A.append([1. if a in c else 0. for i,c in idx]+[1.]); b.append(nu[a])
    Ae=[[1. if i==q else 0. for i,c in idx]+[0.] for q in range(len(facs))]; be=[w for v,w in facs]
    s=linprog([0.]*n+[-1.],A_ub=A,b_ub=b,A_eq=Ae,b_eq=be,bounds=[(0,None)]*n+[(None,None)]); 
    return (-s.fun if s.status==0 else None),{idx[i]:round(s.x[i],4) for i in range(n) if s.status==0 and s.x[i]>1e-9}
def factors(F,nu):
    """alternatives for the numerators: list of lists of vector factors. photon-like (v.k)^2: one square; electron ((v.k+p)^2+1) on shell = (v.k)^2+2(v.k).p : square or one vector"""
    alt=[[]]
    for a in range(F.N):
        for _ in range(-nu[a] if nu[a]<0 else 0):
            v,e,m=F.lines[a]; o=[[(v,1.)]]+([[(v,.5)]] if e else [])
            if m==1 and not e or m==0 and e: o.append([])
            alt=[x+y for x in alt for y in o]
    return alt
if __name__=='__main__':
    H=hosts(3); d=pickle.load(open('../data/A1.pkl','rb')); clo=d['closure']; rng=np.random.default_rng(1); w=[9.]*5
    for F in H.F:
        for _ in range(4000):
            x=np.exp(rng.normal(0,3,F.n0)); u=np.array([F.lines[a][0] for a in range(F.n0)],float); p=np.array([F.lines[a][1] for a in range(F.n0)],float); A=(u.T*x)@u; B=u.T@(x*p); M=(x*p*p).sum(); s=np.linalg.solve(A,B); E1=B@s; W=((u@(-s)+p)**2*x).sum()
            v=np.array(F.lines[F.n0][0],float); G=v@np.linalg.solve(A,v); be=v@s
            w[0]=min(w[0],1-abs(M-W-E1)/M); w[1]=min(w[1],W/M,1-W/M+1e-12); w[2]=min(w[2],1-be*be/(G*E1))
            cs=[]
            for c in circuits(F,range(F.n0),F.lines[F.n0][0]):
                co=np.linalg.lstsq(u[list(c)].T,v,rcond=None)[0]; cs.append((co**2/x[list(c)]).sum())
            w[3]=min(w[3],min(cs)/G); w[4]=max(w[4] if w[4]!=9. else 0,min(cs)/G)
    print('(a) M-W=E1 up to',1-w[0],'| 0<=W<=M, smallest',w[1],'| beta^2<=G E1, smallest gap',w[2],'| best circuit over G between',w[3],'and',w[4])
    for i,c in enumerate(clo):
        f,nu=d['B'][c]; F=H.F[f]; sec=F.sec(nu); on,R=rows(F,sec); el=[a for a in on if F.lines[a][2]]; cv=F.conv(nu,True)
        if min(nu)<0:
            for fa in factors(F,nu): print('(c) function',i,(f,nu),'numerator',fa,'smallest slack %.3f'%lp(F,sec,{a:float(nu[a]) for a in on},fa)[0],'shares',lp(F,sec,{a:float(nu[a]) for a in on},fa)[1])
            for e in el[:]: 
                n2={a:float(nu[a]) for a in on}; n2[e]+=.25; r=lp(F,sec,n2,factors(F,nu)[0]); assert r[0]>1e-6,(i,e,r)
            print('    with one electron power raised by 1/4 the program is still feasible for all electrons'); continue
        if cv:
            m=min(margin(R,{a:nu[a]+(.5 if a==e else 0) for a in on}) for e in el); assert m>0,(i,m)
        else:
            # powers a_e of the electrons with sum t<1: linear program for the largest slack at t=1/2
            for t in (.25,.5,.75):
                A=[[-(-r.get(e,0.)) for e in el]+[1.] for r,c0 in R]; b=[sum(w_*nu[a] for a,w_ in r.items())+c0 for r,c0 in R]
                for e in el: A.append([1. if q==e else 0. for q in el]+[1.]); b.append(nu[e])
                s=linprog([0.]*len(el)+[-1.],A_ub=A,b_ub=b,A_eq=[[1.]*len(el)+[0.]],b_eq=[t],bounds=[(0,None)]*len(el)+[(None,None)]); print('(b) function',i,(f,nu),'power (1-z)^-%.2f: smallest slack %.3f'%(t,-s.fun),{e:round(s.x[k],3) for k,e in enumerate(el) if s.x[k]>1e-9})
    print('(b) rate with a=1/2: all',sum(1 for c in clo if H.F[d['B'][c][0]].conv(d['B'][c][1],True) and min(d['B'][c][1])>=0),'functions without numerator that converge on shell pass')
    # all labels of the module test with numerators
    labs=pickle.load(open('../data/tar0.pkl','rb'))['labels']; from collections import Counter; C=Counter(); ex={}
    for f,nu in labs:
        F=H.F[f]; n=-sum(x for x in nu if x<0)
        if n==0 or n>3 or not F.conv(nu,True): continue
        sec=F.sec(nu); on=[a for a in range(F.n0) if sec>>a&1]; nn={a:float(nu[a]) for a in on}
        v=min((-9. if (r:=lp(F,sec,nn,fa)[0]) is None else r) for fa in factors(F,nu)); C[n,v>1e-7]+=1
        if v<=1e-7: ex.setdefault(n,[]).append((f,nu,round(v,3)))
    print('(c) convergent labels with numerators: (number of numerators, bound found) ->',sorted(C.items())); print('    not bounded in this way, examples',{k:v[:6] for k,v in ex.items()})
