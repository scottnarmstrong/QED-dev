"""Relations needed for the t-derivatives of the angular averages. Writes odecert.pkl."""
import sys; sys.dont_write_bytecode=True
import relation_search as mincert, reduction as red1, angular_coefficients as coefs, random, pickle
from reduction import *; from fractions import Fraction as F
from angular_operators import X,Y,c,A,B,C,s,t,fmpq
def theta_t(n):
    i,j,k=n; o={}
    for (di,dj,dk),q in (((0,1,0),(t+Y*fmpq(1,2))*(-j)),((0,0,1),(t+(c+Y)*fmpq(1,2))*(-k))):
        for e,co in q.terms():
            e=tuple(map(int,e)); m=(i+di-e[0],j+dj-e[1],k+dk-e[2]); d=o.setdefault(m,{}); d[e[3],e[4]]=d.get((e[3],e[4]),0)+F(int(co.p),int(co.q))
    return o
res={}
for n in [(0,0,1),(0,0,2),(-1,0,1),(0,-1,1),(1,0,1),(0,1,1),(1,1,1)]:
    mincert.target=lambda g:theta_t(n)
    b=None
    for a in ((-1,2,4,1),(-2,2,4,2),(-2,3,4,2)):
        x=mincert.minimal('x',a,60)
        if x and (b is None or len(x)<len(b)): b=x
    res[n]=b; print(n,len(b) if b else None,b,flush=True)
pickle.dump(res,open('odecert.pkl','wb'))
