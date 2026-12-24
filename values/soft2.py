from ev import *; import random
"""C letter, bare term: ratio to alpha_0 * (two-loop graph density), from the traces of both; levels factorize so compare hard sums at fixed scale (exponent stripped)."""
import numpy as np
def raw(D,gi,ph,el):   # monomial sum without the exponent/Gamma: physical-scale density prefactor
    n,NE,ln,sb,G=D; r=terms(D,gi,ph,el); s=0
    # undo scale integral
    sg,lev,pl,ex,T=G[gi]; Phi=None
    U=1;Phi=0
    for q in range(3):
        g=[i for i in range(n) if pl[i]==q]
        if not g: continue
        A=np.diag([ph[i] for i in g]).astype(float); v=np.zeros(len(g))
        for e in range(NE):
            if lev[e]==q: w=np.array([ln[e][i] for i in g],float); A+=el[e]*np.outer(w,w); v+=el[e]*w
        U*=np.linalg.det(A); Phi+=sum(ph[i] for i in g) if ex[q] else v@np.linalg.solve(A,v)
    for t,(c,y,p,z,v) in r: m=n+sum(c)-2*n-len(p); s+=t/math.factorial(m-1)*Phi**m
    return s*U*U*sg
def rows(N,g): return N[4].index(g)
A2=load('S_2a.txt'); B2=load('S_2b.txt'); random.seed(3)
for f,T,per,lev in (('i',A2,[0,1,2],[0,1,1,1]),('j',B2,[0,1],[0,1,1])):
    D=load(f'S_{f}.txt'); gi=[i for i,g in enumerate(D[4]) if g[1]==lev and g[3]==[0,0,0]][0]
    for _ in range(3):
        x=[random.uniform(.3,2) for _ in range(7)]; ph=x[:3]; el=x[3:3+D[1]]
        print(f,'ratio C/(alpha_0*two-loop F2):',raw(D,gi,ph,el)/(el[0]*raw(T,0,ph[1:],el[1:])))
