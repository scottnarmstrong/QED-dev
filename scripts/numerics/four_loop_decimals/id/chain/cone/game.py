"""Faces of the Newton polytope of a parametric integrand."""
import math, itertools
import numpy as np, sympy as sp
from scipy.spatial import ConvexHull
from fractions import Fraction as Fr
N = 9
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
