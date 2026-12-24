# Phi >= (3 S_l - a_l)/4 and 0<=Phi<=sum x, random positive parameters, exact fractions
import random
from uf import *
from fractions import Fraction as Fr
rg=random.Random(1); bad=0; N=0
for x in PH:
    n,L,U,F,_=fam(x); w=PH[x]; pos=[[i for i,q in enumerate(w) if q==l] for l in range(L)]; d=[]
    segs=[frozenset(l for l in range(L) if pos[l][0]<=j<pos[l][1]) for j in range(len(w)-1)]
    for s in segs:
        if s not in d: d.append(s)
    ev=lambda P,a:sum(c*__import__('math').prod(q**k for q,k in zip(a,e)) for e,c in P.items())
    for _ in range(300):
        a=[Fr(10)**rg.randint(-3,3)*rg.randint(1,9) for _ in range(n)]; ph=ev(F,a)/ev(U,a); N+=1
        bad+=not 0<=ph<=sum(a[L:]); bad+=any(ph<(3*sum(a[L+t] for t,s in enumerate(d) if l in s)-a[l])/4 for l in range(L))
print('points',N,'violations',bad)
