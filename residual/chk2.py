# (ii) merged labels at d=4 against an independent 4x4 Dirac trace mod p (Euclidean), all ten families
import random,itertools,sys
import numpy as np
from data import *; from fan import geom
p=536870909
while not (p%4==1 and all(p%q for q in range(3,int(p**.5)+1,2))): p-=2
I=next(pow(a,(p-1)//4,p) for a in range(2,50) if pow(a,(p-1)//2,p)==p-1)
inv=lambda a:pow(a%p,p-2,p)
def mm(*Ms):
    r=Ms[0]
    for m in Ms[1:]: r=np.matmul(r,m)%p
    return r
s0=np.eye(2,dtype=np.int64);sx=np.array([[0,1],[1,0]]);sy=np.array([[0,-I],[I,0]])%p;sz=np.array([[1,0],[0,-1]])%p
# Minkowski (+---): g0=sz x 1, gi = i sy x sigma_i ; model of trace in the Kira (mostly minus) convention
g=[np.kron(sz,s0)%p]+[np.kron(I*sy%p,s)%p for s in (sx,sy,sz)]
met=[1,-1,-1,-1]; E4=np.eye(4,dtype=np.int64)
gl=[met[m]*g[m]%p for m in range(4)]
sl=lambda v:sum(int(v[m])*gl[m] for m in range(4))%p
dot=lambda a,b:sum(met[m]*int(a[m])*int(b[m]) for m in range(4))%p
tr=lambda m:int(np.trace(m))%p
def one(F,fi,rng):
    V,m2=geom(F); V=[[-z for z in v] if v[3]==-1 else v for v in V]; k=[[rng.randrange(p) for _ in range(4)] for _ in range(3)]+[[1,0,0,0]]
    mom=[[sum(V[i][r]*k[r][m] for r in range(4))%p for m in range(4)] for i in range(9)]
    D=[(dot(v,v)-m2[i])%p for i,v in enumerate(mom)]
    seg=SEG[fi]; ph=PH[fi]; H=(E4+g[0])%p; tot=0
    for j in range(5):
        slots=[seg[i] if i<=j else seg[i-1] for i in range(6)]
        S=[(sl(mom[q])+E4)*inv(D[q])%p for q in slots]   # incoming -> outgoing
        r=list(itertools.product(range(4),repeat=3)); ra=np.array(r)
        sg=np.array([met[a]*met[b]*met[c] for a,b,c in r])%p
        G=np.array(g)
        vi=iter(range(6)); vert=[None if i==j+1 else next(vi) for i in range(7)]
        def line(Sl,mu):
            M=np.broadcast_to(E4,(64,4,4))
            for i in range(7):
                X=g[mu][None] if vert[i] is None else G[ra[:,ph[vert[i]]]]
                M=mm(X,M)
                if i<6: M=mm(Sl[i][None],M)
            return (M*sg[:,None,None]%p).sum(0)%p
        V0=[line(S,mu) for mu in range(4)]
        h=inv(2)
        for a in range(1,4):
            for mu in range(4):
                W=0
                for i in range(6):
                    c=(h if i<=j else -h)
                    Sl=list(S); Sl[i]=mm(S[i],g[a],S[i])*(c%p)%p
                    W=(W+line(Sl,mu))%p
                B=(gl[mu]@g[a]-g[a]@gl[mu])%p
                # candidates kept separate: Y1,Y2,T1
                y1=tr(mm(mm(H,B,H),W)); y2=tr(mm((mm(H,B,g[a])-mm(g[a],B,H))%p,V0[mu]))
                res[0]=(res[0]+y1)%p; res[1]=(res[1]+y2)%p
        for mu in range(4): res[2]=(res[2]+tr(mm(mm(H,gl[mu],H),V0[mu])))%p
    q3=inv(D[0]*D[1]*D[2]); res[:]=[z*q3%p for z in res]
    lab=0
    for l,c in merged(F).items():
        t=ev(c,4)%p
        for q,e in zip(D,l): t=t*pow(q if e<=0 else inv(q),abs(e),p)%p
        lab=(lab+t)%p
    return lab
rng=random.Random(3)
for fi,x in enumerate('abcdefghij'):
    F=setE(x); rows=[]
    for t in range(5):
        res=[0,0,0]; lab=one(F,fi,rng); rows.append(res+[lab])
    # solve lab = a y1 + b y2 + c t1 from 3 points, test on 2 more
    A=[r[:] for r in rows[:3]]
    for c in range(3):
        q=next(r for r in range(c,3) if A[r][c]); A[c],A[q]=A[q],A[c]; iv=inv(A[c][c]); A[c]=[z*iv%p for z in A[c]]
        for r in range(3):
            if r!=c: f=A[r][c]; A[r]=[(z-f*w)%p for z,w in zip(A[r],A[c])]
    co=[A[i][3] for i in range(3)]
    ok=all((sum(a*b for a,b in zip(co,r))-r[3])%p==0 for r in rows[3:])
    fr=lambda v:next(((a,b) for b in range(1,65) for a in [((v*b+p//2)%p)-p//2] if abs(a)<5000),v)
    print(F['name'],'fit coefficients',[fr(v) for v in co],'verified on extra points:',ok,flush=True)
