"""Exact ray certificate (Lemma U + box). alpha_i=exp(-x_i). A term is
   |term| <= const * alpha^mu * prod P^(e_P) * prod_q exp(-A_q^2/prod B_q)   (e_P real of either sign, P positive coefficients >=1).
 m(x) = <mu+1,x> + sum e_P tau_P(x) + N sum_q max(0, sum tau_B - 2 tau_A),  tau_P(x)=min over monomials <x,beta>.
 m is linear on the cones of the arrangement below, all cones are pointed, so m(x) >= kap*|x|_1 for all x iff it holds on the rays."""
import itertools,numpy as np
def pm(A,B): return tuple(sorted({tuple(x+y for x,y in zip(a,b)) for a in A for b in B}))
def pa(*L): return tuple(sorted({a for l in L for a in l}))
def normals(n,polys,exps):
    H={tuple(int(i==j) for j in range(n)) for i in range(n)}
    for P in polys:
        for a,b in itertools.combinations(P,2): H.add(tuple(x-y for x,y in zip(a,b)))
    for A,B in exps:
        BB=[(0,)*n]
        for b in B: BB=pm(BB,b)
        for a in A:
            for b in BB: H.add(tuple((2*x if B else x)-y for x,y in zip(a,b)))
    r=set()
    for h in H:
        g=np.gcd.reduce(h)
        if g==0: continue
        h=tuple(int(x//g) for x in h); s=next(x for x in h if x); r.add(h if s>0 else tuple(-x for x in h))
    return sorted(r)
def rays(n,H):
    H=np.array(H,dtype=np.int64); out=set(); combs=itertools.combinations(range(len(H)),n-1)
    while True:
        c=np.array(list(itertools.islice(combs,400000)),dtype=np.int64)
        if not len(c): break
        M=H[c]; v=np.zeros((len(c),n),dtype=np.int64)
        for i in range(n):
            cols=[j for j in range(n) if j!=i]; v[:,i]=(-1)**i*det(M[:,:,cols])
        v=v[np.any(v!=0,1)]; g=np.gcd.reduce(v,axis=1); v//=g[:,None]; v=np.unique(v,axis=0); out|=set(map(tuple,v.tolist()))
    out|={tuple(-x for x in v) for v in out}
    return np.array(sorted(out),dtype=np.int64)
def det(M):
    n=M.shape[1]
    if n==1: return M[:,0,0]
    if n==2: return M[:,0,0]*M[:,1,1]-M[:,0,1]*M[:,1,0]
    return sum((-1)**j*M[:,0,j]*det(M[:,1:][:,:,[k for k in range(n) if k!=j]]) for j in range(n))
class Fan:
    def __init__(s,n,polys,exps,verbose=True):
        s.n=n; H=normals(n,polys,exps); s.R=rays(n,H); s.t={}; s.abs=np.abs(s.R).sum(1); s.nH=len(H)
        if verbose: print('hyperplanes',len(H),'rays',len(s.R),flush=True)
    def tau(s,P):
        if P not in s.t: s.t[P]=(s.R@np.array(P,dtype=np.int64).T).min(1)
        return s.t[P]
    def m(s,mu,pows,exps,N):
        r=s.R@(np.array(mu,float)+1)
        for P,k in pows: r=r+k*s.tau(P)
        for A,B in exps: r=r+N*np.maximum(0,(sum(s.tau(b) for b in B)-2*s.tau(A)) if B else -s.tau(A))
        return r
    def kap(s,mu,pows,exps,N=12):
        q=s.m(mu,pows,exps,N)/s.abs; i=q.argmin(); return float(q[i]),tuple(s.R[i])
