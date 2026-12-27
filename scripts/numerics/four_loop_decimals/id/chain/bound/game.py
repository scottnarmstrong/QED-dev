"""Recursion for the bound of the pole order of a label."""
import sys,itertools,math
from functools import lru_cache
import numpy as np
from scipy.spatial import ConvexHull
sys.setrecursionlimit(100000)
N=9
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
class Fam:
    def sector(s,S):
        if S not in s.sec:
            out=[i for i in range(N) if i not in S]
            E=[tuple(a[i] for i in S) for a in s.G if all(a[i]==0 for i in out)]
            fa=facets(E);deg=((-1,)*len(S),-4);assert deg in fa
            rows=[u for u in fa if u!=deg and u[1]!=0]
            for mu,m in fa:
                if m==0:assert min(mu)>=0
            inc=sorted(set(tuple(sum(p*q for p,q in zip(mu,a))-m for mu,m in rows) for a in E))
            s.sec[S]=(rows,inc,E,make(inc),fa)
        return s.sec[S]
    def terms(s,n):
        """the terms (nu on S, k) of the derivatives in the lines with n_i<=0, at x_i=0"""
        S=tuple(i for i in range(N) if n[i]>0);neg=[(i,-n[i]) for i in range(N) if n[i]<0]
        rest=[i for i in range(N) if n[i]<=0]
        A=[a for a in s.G if any(a[i]>0 for i,_ in neg) and all(a[i]==0 for i in rest if i not in dict(neg))]
        res=set();goal=tuple(k for _,k in neg)
        def go(start,left,acc,k):
            if not any(left):res.add((acc,k));return
            for j in range(start,len(A)):
                l=tuple(b-A[j][i] for (i,_),b in zip(neg,left))
                if min(l)>=0:go(j,l,tuple(p+A[j][i] for p,i in zip(acc,S)),k+1)
        go(0,goal,tuple(n[i] for i in S),0)
        return S,res
def make(inc):
    @lru_cache(None)
    def B(v):
        bad=[j for j,t in enumerate(v) if t<=0]
        if not bad:return 0
        best=99
        for j in sorted(bad,key=lambda j:v[j]==0):
            c=(v[j]==0);w=0
            for a in inc:
                if a[j]>0:
                    w=max(w,B(tuple(min(p+q,1) for p,q in zip(v,a))))
                    if c+w>=best:break
            best=min(best,c+w)
            if best==0 or best==lower(v):break
        return best
    def lower(v):return 1 if all(t>=0 for t in v) and any(t==0 for t in v) else 0
    return B
def bound(F,n):
    S,te=F.terms(n);rows,inc,E,B,_=F.sector(S);r=0;w=None
    for nu,k in te:
        v=tuple(min(1,sum(p*q for p,q in zip(mu,nu))-m*(2+k)) for mu,m in rows);b=B(v)
        if b>r:r=b;w=(nu,k)
    return r,w,S
