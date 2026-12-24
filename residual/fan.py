"""Exact U, F polynomials (dicts exponent->int) and rays of the normal fan of Newt(prod polys)."""
import itertools,numpy as np
from fractions import Fraction
from math import gcd
from functools import reduce
def padd(a,b,s=1):
    r=dict(a)
    for k,v in b.items():
        r[k]=r.get(k,0)+s*v
        if r[k]==0: del r[k]
    return r
def pmul(a,b):
    r={}
    for k,v in a.items():
        for l,u in b.items():
            m=tuple(x+y for x,y in zip(k,l)); r[m]=r.get(m,0)+u*v
    return {k:v for k,v in r.items() if v}
def rank1(q):  # quad = v v^T ; recover v
    for i in range(4):
        if q[i][i]:
            assert q[i][i]==1; return [q[i][j] for j in range(4)]
    raise ValueError
def geom(F):
    V=[rank1(q) for q in F['quad']]
    for v,q in zip(V,F['quad']): assert all(v[i]*v[j]==q[i][j] for i in range(4) for j in range(4))
    # Kira const=-m^2 (Minkowski), Euclid const=+m^2
    m2=[abs(c) for c in F['const']]
    return V,m2
def lin(n,c): return {tuple(int(j==i) for j in range(n)):x for i,x in enumerate(c) if x}
def det(M,n):
    k=len(M)
    if k==0: return {(0,)*n:1}
    r={}
    for j in range(k):
        r=padd(r,pmul(M[0][j],det([row[:j]+row[j+1:] for row in M[1:]],n)),(-1)**j)
    return r
def UF(V,m2,lines,loops=(0,1,2)):
    n=len(lines); L=list(loops)
    A=[[lin(n,[V[i][a]*V[i][b] for i in lines]) for b in L] for a in L]
    b=[lin(n,[V[i][a]*V[i][3] for i in lines]) for a in L]
    U=det(A,n)
    diag=lin(n,[m2[i]-V[i][3]**2 for i in lines])
    F=pmul(U,diag)
    k=len(L)
    for i in range(k):
        for j in range(k):
            mi=[[A[r][c] for c in range(k) if c!=j] for r in range(k) if r!=i]
            F=padd(F,pmul(pmul(b[i],b[j]),det(mi,n)),(-1)**(i+j))
    return U,F
def verts(P):
    pts=np.array(sorted(P)); return pts
def rays(polys,n):
    """primitive rays (min convention) of the common normal fan modulo (1..1)"""
    from scipy.spatial import ConvexHull
    pts=np.zeros((1,n),int)
    for P in polys:
        q=np.array(sorted(P)); pts=np.unique((pts[:,None,:]+q[None,:,:]).reshape(-1,n),axis=0)
        # reduce to hull vertices
        x=pts[:,:-1].astype(float)
        c=x-x.mean(0); u,s,vt=np.linalg.svd(c,full_matrices=False); r=(s>1e-8).sum()
        if len(pts)>r+1 and r>1:
            h=ConvexHull(c@vt[:r].T,qhull_options='Qt'); pts=pts[np.unique(h.vertices)]
            if P is polys[-1]:
                eq=h.equations; out=set()
                for e in eq:
                    w=np.zeros(n); w[:-1]=-(vt[:r].T@e[:r]); w-=w.min(); w/=w.max()
                    for D in range(1,13):
                        z=w*D
                        if np.abs(z-z.round()).max()<1e-6: break
                    else: raise ValueError(w)
                    z=[int(t) for t in z.round()]; g=reduce(gcd,z); out.add(tuple(t//g for t in z))
                # exact recheck of rank of each facet
                return sorted(out),r
def order(P,w): return min(sum(a*b for a,b in zip(k,w)) for k in P)
