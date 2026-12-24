"""Margin certificates. Term = monomial alpha^mu * prod P^-k (k>=0, positive coefficients) * prod exp(-c A^2/B) (exp -> (A^2/B)^-n, n>=0 free).
Claim checked by LP: for every sign vector s in {+-1}^n there are n's and points q_P in Newt(P) with  mu+1+kap*s = sum k_P q_P (measure dalpha/alpha). Then |term| prod(alpha) <= C prod min(alpha,1/alpha)^kap."""
import itertools,functools,numpy as np
from scipy.optimize import linprog
def newt(P): return sorted(P)          # list of exponent tuples
def pm(A,B): return sorted({tuple(x+y for x,y in zip(a,b)) for a in A for b in B})
def pa(*L): return sorted({a for l in L for a in l})
@functools.lru_cache(None)
def solve(N,mu,den,exps,rel,Nmax=12.,kapmax=2.):
    """mu tuple, den tuple of (poly tuple, k), exps tuple of (A, tuple of B's): factor exp(-A^2/prod B), or exp(-A) for empty B; rel: list of (numerator poly,k): expanded with every vertex.
    returns min over s of max kappa"""
    best=9
    polys={}
    for P,k in den: polys[P]=polys.get(P,0)+k
    nex=len(exps); plist=list(dict.fromkeys(list(polys)+[z for A,B in exps for z in (A,)+B]))
    for num in itertools.product(*[P for P,k in rel]):
        m=np.array(mu,float)+1
        for v,(P,k) in zip(num,rel): m=m+k*np.array(v)
        # vars: kap, n_1..n_nex, lambda_{P,vertex}>=0 ; sum_v lambda = total exponent of P
        off={}; c=1+nex
        for P in plist: off[P]=c; c+=len(P)
        for s in itertools.product((1,-1),repeat=N):
            A=np.zeros((N+len(plist),c)); b=np.zeros(N+len(plist))
            for i in range(N): A[i,0]=-s[i]; b[i]=m[i]
            for P in plist:
                for j,v in enumerate(P):
                    for i in range(N): A[i,off[P]+j]=v[i]
            for r,P in enumerate(plist):
                for j in range(len(P)): A[N+r,off[P]+j]=1
                b[N+r]=polys.get(P,0)
            for q,(X,B) in enumerate(exps):
                A[N+plist.index(X),1+q]-=2 if B else 1
                for B_ in B: A[N+plist.index(B_),1+q]+=1
            o=np.zeros(c); o[0]=-1
            z=linprog(o,A_eq=A,b_eq=b,bounds=[(-5,kapmax)]+[(0,Nmax)]*nex+[(0,None)]*(c-1-nex),method='highs')
            if z.status!=0: return -9.
            best=min(best,-z.fun)
            if best<=1e-9: return best
    return best
