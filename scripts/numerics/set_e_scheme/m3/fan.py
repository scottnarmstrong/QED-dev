"""Complete common fan: normal fan of Newt(prod of all U_j, E numerators, E denominators, (num+den)). Rays = facet normals, integer, exact checks."""
import numpy as np, itertools, sys
from math import gcd
from fractions import Fraction as Fr
from scipy.spatial import ConvexHull
from dens import *
def supp(P,L): 
    ix=[AN.index(l) for l in L]; return sorted({tuple(int(e[i]) for i in ix) for e in P.to_dict()})
def verts(pts):
    pts=np.array(sorted(set(pts)))
    if len(pts)<=2: return [tuple(p) for p in pts]
    q=pts-pts[0]; r=np.linalg.matrix_rank(q)
    if r==pts.shape[1]:
        h=ConvexHull(pts); return [tuple(int(x) for x in pts[i]) for i in h.vertices]
    u,s,vt=np.linalg.svd(q.astype(float),full_matrices=False); pr=q@vt[:r].T
    if r==1: return [tuple(int(x) for x in pts[i]) for i in (int(pr.argmin()),int(pr.argmax()))]
    h=ConvexHull(pr); return [tuple(int(x) for x in pts[i]) for i in h.vertices]
def polys(ts,L):
    s={}
    def add(P): 
        k=tuple(supp(P,L))
        if len(k)>1: s[k]=1
    for z in ts:
        for U in z['Us']: add(U)
        for a,b in z['E']: add(a); add(b); add(a+b)
        for a,b in z['v'].values(): add(b)
    return sorted(s,key=len)
def nullvec(M):
    M=[[Fr(int(x)) for x in r] for r in M]; n=len(M[0]); piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; iv=1/M[r][c]; M[r]=[x*iv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    fr=[c for c in range(n) if c not in piv]; assert len(fr)==1,(len(fr))
    v=[Fr(0)]*n; v[fr[0]]=Fr(1)
    for i,c in enumerate(piv): v[c]=-M[i][fr[0]]
    m=1
    for x in v: m=m*x.denominator//gcd(m,x.denominator)
    v=[int(x*m) for x in v]; g_=0
    for x in v: g_=gcd(g_,x)
    return [x//g_ for x in v]
def fan(ts,L):
    ps=polys(ts,L); S=[tuple([0]*len(L))]
    for p in ps: S=verts([tuple(a+b for a,b in zip(x,y)) for x in S for y in verts(p)])
    P=np.array(S,dtype=np.int64); h=ConvexHull(P); rays={}
    for eq in np.unique(np.round(h.equations,8),axis=0):
        I=np.nonzero(abs(P@eq[:-1]+eq[-1])<1e-5)[0]; v=nullvec([P[i]-P[I[0]] for i in I[1:]]); val=P@np.array(v); c=val[I[0]]
        if (val<c).any(): v=[-x for x in v]; val=-val; c=-c
        assert (val>=c).all(),'not a facet'; rays[tuple(v)]=np.nonzero(val==c)[0]
    # exact completeness: ridges (codim-2 faces) of every facet lie in exactly two facets
    F=[frozenset(x.tolist()) for x in rays.values()]; n=len(L)
    rk=lambda I:np.linalg.matrix_rank(P[sorted(I)]-P[min(I)]) if len(I)>1 else 0
    return ps,P,rays,F
def closed(P,F,n):
    """each ridge of each facet (its own hull) is the intersection with exactly one other facet"""
    for f in F:
        I=sorted(f); q=(P[I]-P[I[0]]).astype(float); u,s,vt=np.linalg.svd(q,full_matrices=False); pr=q@vt[:n-1].T
        h=ConvexHull(pr); rid={}
        for eq in np.unique(np.round(h.equations,9),axis=0): rid[frozenset(I[k] for k in np.nonzero(abs(pr@eq[:-1]+eq[-1])<1e-7)[0])]=1
        for r in rid:
            if sum(1 for g_ in F if r<=g_)!=2: return False
    return True
if __name__=='__main__':
    for k in 'tS':
        for f,L in ((f2b,AN[:4]),(f2a,AN[:5])):
            ps,P,rays,F=fan(f(k),L); n=len(L); M=max(abs(x) for r in rays for x in r)
            print(k,f.__name__,'polys',len(ps),'vertices(maximal cones)',len(P),'rays',len(rays),'max entry',M,'mixed-sign photon rays',sum(1 for r in rays if r[0]*r[1]<0),'closed',closed(P,F,n),flush=True)
