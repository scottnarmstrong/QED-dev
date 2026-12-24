# U, F of f2a, f2b, f3a..f3j from the photon word and the merging of equal-momentum lines (own code). F = b^T adj(M) b with p^2=m=1.
import itertools
PH=dict(zip(['2a','2b']+list('abcdefghij'),[[0,1,0,1],[0,1,1,0],[0,1,0,2,1,2],[0,1,0,2,2,1],[0,1,2,0,1,2],[0,1,2,0,2,1],[0,1,1,2,0,2],[0,1,2,1,0,2],[0,1,2,2,0,1],[0,1,1,2,2,0],[0,1,2,1,2,0],[0,1,2,2,1,0]]))
def mul(a,b):
    r={}
    for k,v in a.items():
        for l,w in b.items():
            q=tuple(x+y for x,y in zip(k,l)); r[q]=r.get(q,0)+v*w
    return {k:v for k,v in r.items() if v}
def add(a,b,s=1):
    r=dict(a)
    for k,v in b.items(): r[k]=r.get(k,0)+s*v
    return {k:v for k,v in r.items() if v}
def fam(x):
    w=PH[x]; L=max(w)+1; pos=[[i for i,q in enumerate(w) if q==l] for l in range(L)]
    segs=[frozenset(l for l in range(L) if pos[l][0]<=j<pos[l][1]) for j in range(len(w)-1)]; dist=[]
    for s in segs:
        if s not in dist: dist.append(s)
    n=L+len(dist); one=lambda i:{tuple(int(i==j) for j in range(n)):1}
    M=[[{} for _ in range(L)] for _ in range(L)]; b=[{} for _ in range(L)]
    for l in range(L): M[l][l]=add(M[l][l],one(l))
    for t,s in enumerate(dist):
        for l in s:
            b[l]=add(b[l],one(L+t))
            for m in s: M[l][m]=add(M[l][m],one(L+t))
    def det(A):
        if not A: return {(0,)*n:1}
        r={}
        for j in range(len(A)):
            if A[0][j]: r=add(r,mul(A[0][j],det([q[:j]+q[j+1:] for q in A[1:]])),(-1)**j)
        return r
    U=det(M); F={}
    for i in range(L):
        for j in range(L): F=add(F,mul(mul(b[i],b[j]),det([[M[p][q] for q in range(L) if q!=j] for p in range(L) if p!=i])),(-1)**(i+j))
    return n,L,U,F,[segs.count(s) for s in dist]
