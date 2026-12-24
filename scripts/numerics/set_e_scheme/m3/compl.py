from verify import *
from fractions import Fraction as Fr
def solve(A,b):
    n=len(A); M=[[Fr(int(x)) for x in r]+[Fr(int(y))] for r,y in zip(A,b)]
    for c in range(n):
        p=next(i for i in range(c,n) if M[i][c]); M[c],M[p]=M[p],M[c]; iv=1/M[c][c]; M[c]=[x*iv for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]: f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[c])]
    return tuple(r[n] for r in M)
def full(nf,k):
    LL=AN[:4] if nf=='f2b' else AN[:5]; ps,P,rays,F=fan(globals()[nf](k),LL); V=np.array(list(rays),dtype=np.int64); n=V.shape[1]; c=(P@V.T).min(0); S={tuple(p) for p in P.tolist()}
    idx=np.array(list(itertools.combinations(range(len(V)),n)),dtype=np.int32); cand={}
    for q in np.array_split(idx,max(1,len(idx)//200000)):
        A=V[q].astype(float); ok=abs(np.linalg.det(A))>.5; q=q[ok]; x=np.linalg.solve(A[ok],c[q].astype(float)[...,None])[...,0]
        f=((x@V.T.astype(float))>=c-1e-6).all(1)
        for y,s in zip(x[f],q[f]): cand.setdefault(tuple(np.round(y*1000).astype(int)),s)
    ex={solve(V[s],c[s]) for s in cand.values()}; ex={y for y in ex if all(sum(int(v[i])*y[i] for i in range(n))>=int(cc) for v,cc in zip(V,c))}
    notin=[y for y in ex if y not in S]; miss=[s for s in S if s not in ex]
    print(nf,k,'rays',len(V),'points',len(S),'exact vertices of Q',len(ex),'Q-vertices not in point set',len(notin),[tuple(map(str,y)) for y in notin[:3]],'points that are not vertices',len(miss),miss[:3],flush=True)
for a in (('f2b','t'),('f2b','S'),('f2a','S'),('f2a','t')): full(*a)
