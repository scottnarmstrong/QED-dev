"""numerator tables used here = Lean tables f2?V0pTarget ++ ctF2?V0Rem at d=4, as functions of the denominators (exact, random rational points)."""
import sys,os; sys.path.insert(0,'eng'); os.chdir('eng')
sys.dont_write_bytecode=True
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from pointwise import target
sys.path.insert(0,'src'); from objs import *
from fractions import Fraction as Q; import random
ev=lambda c:sum(int(z)*4**i for i,z in enumerate(c))
for x,n in (('2a','F2aV0'),('2b','F2bV0')):
    i,L,rem=target(n); V,m2=geo(x); mine=numer('p',tokens(x),V,m2); ok=0
    for _ in range(50):
        P=[Q(random.randint(1,99),random.randint(1,99)) for _ in range(5)]   # k1^2,k2^2,D1,D12,D2 Euclid
        # f2a third row: D2; f2b lean fifth: (k1+k2)^2 = P0+P1+P3-P2-P4 ; here fifth: (k2+p)^2 = P4-1
        pl=P[:4]+([P[4]] if x=='2a' else [P[0]+P[1]+P[3]-P[2]-P[4]]); pm_=P[:4]+([P[4]] if x=='2a' else [P[4]-1])
        def f(T,p,g):
            s=Q(0)
            for l,c in T:
                l=g(l); t=Q(ev(c))*(-1)**(sum(l)%2)
                for a,b in zip(l,p): t*=b**-a
                s+=t
            return s
        ok+= f(list(L)+list(rem),pl,lambda l:tuple(l[:5]))==f(mine,pm_,lambda l:(l[0],l[1],l[3],l[4],l[5]))
    print(n,'equal at',ok,'of 50 points; without Rem equal:',f(list(L),pl,lambda l:tuple(l[:5]))==f(mine,pm_,lambda l:(l[0],l[1],l[3],l[4],l[5])))
