"""Laurent solutions at s = 0 modulo a prime."""
import sys; from sysA import *
p=2**61-1; from math import comb
lo=int(sys.argv[1]); K=int(sys.argv[2])
L=[]; N={}
for i in range(n):
    l=fl.fmpz_poly([1])
    for (a,b),(x,y) in A.items():
        if a==i: l=l*(y//l.gcd(y))
    L.append(l)
    for (a,b),(x,y) in A.items():
        if a==i: N[i,b]=x*(l//y)
def low(q): return next(k for k,c in enumerate(q.coeffs()) if c)
ks=range(-lo,K+1); ix=lambda i,k:(k+lo)*n+i
rows=[]
for i in range(n):
    top=min([K-1+low(L[i])]+[K+low(q) for (a,b),q in N.items() if a==i])
    lowm=min([-lo-1+low(L[i])]+[-lo+low(q) for (a,b),q in N.items() if a==i])
    for m in range(lowm,top+1):
        r={}
        for d_,c in enumerate(L[i].coeffs()):
            k=m-d_+1
            if -lo<=k<=K and c and k: r[ix(i,k)]=(r.get(ix(i,k),0)+int(c)*k)
        for (a,b),q in N.items():
            if a==i:
                for d_,c in enumerate(q.coeffs()):
                    k=m-d_
                    if -lo<=k<=K and c: r[ix(b,k)]=r.get(ix(b,k),0)-int(c)
        if r: rows.append(r)
nv=n*len(ks)
def rref(R):
    M=fl.nmod_mat(len(R),nv,[0]*(len(R)*nv),p)
    for a,r in enumerate(R):
        for j,c in r.items(): M[a,j]=c%p
    return M.rank()
def rk(M): return M.rank()
M=fl.nmod_mat(len(rows),nv,[0]*(len(rows)*nv),p)
for a,r in enumerate(rows):
    for j,c in r.items(): M[a,j]=c%p
X,nul=M.nullspace(); print('Laurent from s^-%d to s^%d: unknowns'%(lo,K),nv,'equations',len(rows),'kernel',nul)
W=[[int(X[a,b]) for b in range(nul)] for a in range(nv)]
def rank(idx): return fl.nmod_mat(len(idx),nul,[W[a][b] for a in idx for b in range(nul)],p).rank()
for T in (K-12,K-9,K-6):
    lowix=[ix(i,k) for k in range(-lo,T+1) for i in range(n)]; print('  projection to orders <= %d: dimension'%T,rank(lowix),'| lowest order in it',next(k for k in ks if rank([ix(i,q) for q in range(-lo,k+1) for i in range(n)])))
Vv=[ix(0,k) for k in ks]; T=K-9; full=rank([ix(i,k) for k in range(-lo,T+1) for i in range(n)])
print('ranks of the coefficients of V, order by order:',[(k,rank([ix(0,q) for q in range(-lo,k+1)])) for k in range(-lo,T+1)],'of',full)
