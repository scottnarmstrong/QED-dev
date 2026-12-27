"""The facets of the convex hull of a set of integer points, proposed by scipy (floating point) and
checked in exact integers: the rows are valid and the cone which they cut out has no further rays."""
import math
import numpy as np
from scipy.spatial import ConvexHull
from fractions import Fraction as Fr
from math import gcd
def prim(v):
    g=gcd(*v);return tuple(t//g for t in v)
def inverse_columns(M):
    n=len(M);A=[[Fr(x) for x in r]+[Fr(i==j) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(i for i in range(c,n) if A[i][c]!=0);A[c],A[p]=A[p],A[c];q=A[c][c];A[c]=[x/q for x in A[c]]
        for i in range(n):
            if i!=c and A[i][c]!=0:f=A[i][c];A[i]=[x-f*y for x,y in zip(A[i],A[c])]
    out=[]
    for j in range(n):
        col=[A[i][n+j] for i in range(n)];l=1
        for x in col:l=l*x.denominator//gcd(l,x.denominator)
        out.append(prim(tuple(int(x*l) for x in col)))
    return out
def independent(R,n):
    pick=[];red=[]
    for k,r in enumerate(R):
        v=[Fr(x) for x in r]
        for p,b in red:
            if v[p]!=0:f=v[p];v=[x-f*y for x,y in zip(v,b)]
        p=next((i for i,x in enumerate(v) if x!=0),None)
        if p is None:continue
        q=v[p];red.append((p,[x/q for x in v]));pick.append(k)
        if len(pick)==n:return pick
    return None
def rays(R):
    n=len(R[0]);b=independent(R,n)
    if b is None:return None                       # cone contains a line: rows certainly not complete
    dot=lambda u,v:sum(x*y for x,y in zip(u,v));V=inverse_columns([R[k] for k in b]);done=list(b)
    Z=[(v,frozenset(k for k in done if dot(R[k],v)==0)) for v in V]
    for k in range(len(R)):
        if k in b:continue
        P=[(v,z,dot(R[k],v)) for v,z in Z];pos=[p for p in P if p[2]>0];neg=[p for p in P if p[2]<0]
        new=[(v,z|({k} if d==0 else set())) for v,z,d in P if d>=0]
        for v,z,d in pos:
            for w,y,e in neg:
                c=z&y
                if len(c)>=n-2 and not any(c<=t and u!=v and u!=w for u,t,_ in P):
                    x=prim(tuple(d*q-e*p for p,q in zip(v,w)));new.append((x,frozenset(j for j in done if dot(R[j],x)==0)|{k}))
        done.append(k);Z=[(v,frozenset(z)) for v,z in new]
    return [v for v,_ in Z]
def check(rows,E):
    """None if valid and complete, otherwise a message"""
    S=set(map(tuple,E))
    for mu,m in rows:
        if any(sum(p*q for p,q in zip(mu,a))<m for a in S):return 'invalid row',(mu,m)
    V=rays([tuple(mu)+(-m,) for mu,m in rows])
    if V is None:return 'not pointed',None
    for v in V:
        s=v[-1]
        if s<=0 or any(x%s for x in v[:-1]) or tuple(x//s for x in v[:-1]) not in S:return 'extra ray',v
    return None

def facets(E):
    """facets of the convex hull of the points E (integers): primitive (mu,m), <mu,a> >= m"""
    E=np.array(sorted(E));n=E.shape[1]
    if n==1:lo,hi=E.min(),E.max();return [((1,),int(lo)),((-1,),int(-hi))]
    H=ConvexHull(E,qhull_options='Qt' if n<5 else 'Qx Qt');r=set()
    for e in H.equations:
        v=-e[:-1];k=np.abs(v)[np.abs(v)>1e-9].min();ok=False
        for q in range(1,13):
            w=v/k*q;i=np.rint(w)
            if np.abs(w-i).max()<1e-6:ok=True;break
        assert ok,v
        mu=[int(t) for t in i];g=math.gcd(*mu);mu=tuple(t//g for t in mu);m=int((E@np.array(mu)).min())
        assert np.linalg.matrix_rank(E[E@np.array(mu)==m]-E[E@np.array(mu)==m][0])==n-1
        r.add((mu,m))
    return sorted(r)
