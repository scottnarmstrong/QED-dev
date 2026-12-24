"""literal gOp of SetEGaussLift (polynomials, sympy) against wick at random (s,c) not coming from a parameter point"""
import sympy as sp,random,leanside as Ls
from leanside import *
X=sp.symbols('x0:10'); T={3:(3,4,5),0:0}; c=lambda j,k:X[[[3,4,5],[4,6,7],[5,7,8]][j][k]]
def gop(L,e,i,Q):
    ls=sum(L[i][j]*X[j] for j in range(3)); lc=[sum(L[i][k]*c(j,k) for k in range(3)) for j in range(3)]
    m=X[9]*sum(L[i][j]*lc[j] for j in range(3))-ls**2+2*e[i]*ls
    D=[2*lc[j]*(e[i]-ls) for j in range(3)]+[-2*lc[a]*lc[b] for a,b in((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))]
    return sp.expand(m*Q-sum(D[q]*sp.diff(Q,X[q]) for q in range(9)))
L=[e1,e2,e3,e1,s12,s123,s13,s12,s13]; e=[0,0,0,1,1,1,1,0,0]; rng=random.Random(5)
for K in ([0,0,0,1,1,0,1,0,0],[0,1,0,2,0,1,0,1,0],[1,0,1,0,1,2,0,0,0]):
    Q=sp.Integer(1)
    for i in reversed(range(9)):
        for _ in range(K[i]): Q=gop(L,e,i,Q)
    v=[rng.randrange(1000) for _ in range(9)]; d=7
    a=int(Q.subs(dict(zip(X,v+[d]))))%P; R=Ring(1); s=(-1)**(sum(K)%2); b=G('t',L,e,None,d).mean(R,[[z] for z in v[:3]],[[z] for z in v[3:]],[0]*9,[([-k for k in K],[s])])[0]
    print(K,a==b)
