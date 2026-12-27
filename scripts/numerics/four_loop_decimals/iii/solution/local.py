"""Local expansions of the system for F (49 functions) and G at a point c (0, 1, 4, 16, a regular point, or infinity).
t = T-c (or 1/T), L = log t. Solutions t^s sum_{k,a} Y[k][a] t^k L^a, s = 0 or 1/2; exact for small k (all resonances), then balls."""
from place import *
from flint import fmpq, fmpq_mat, arb, arb_mat, acb, acb_mat, ctx
D=closed_system(); n=D['n']; N=n-1
pol=[0,1,2,4,16]; Q=[0,1,4,16]
AE=[list(e)+[0]*(5-len(e)) for e in D['ae']]
def ev(l,x):
    r=fmpq(0)
    for c in reversed(l): r=r*x+c
    return r
R={q:fmpq_mat(N,N) for q in Q}
for i in range(1,n):
    for j,l in enumerate(D['am'][i]):
        if l:
            assert j>0
            for q in Q:
                e=AE[i][pol.index(q)]
                if e:
                    assert e==1
                    d=fmpq(D['ak'][i])
                    for p,x in zip(pol,AE[i]):
                        if p!=q: d=d*fmpq(q-p)**x
                    R[q][i-1,j-1]=ev(l,fmpq(q))/d
def gser(c,M):
    """The row of G: dG/dT = sum g_j F_j. Returns (order, [row vectors]) of t*g(t), or of -T*g at infinity."""
    k=D['ak'][0]; e=AE[0]; out=[]
    l=[(j,x) for j,x in enumerate(D['am'][0]) if x]; dm=max(len(x) for _,x in l)-1
    if c is None:
        num=[fmpq_mat(1,N) for _ in range(dm+1)]
        for j,x in l:
            for a,v in enumerate(x): num[dm-a][0,j-1]=fmpq(-v,k)
        o=sum(e)-dm-1; fac=[(-p,1,x) for p,x in zip(pol,e)]
    else:
        num=[fmpq_mat(1,N) for _ in range(dm+1)]
        for j,x in l:  # Taylor shift
            y=[fmpq(v) for v in x]
            for i in range(len(y)):
                for m in range(len(y)-2,i-1,-1): y[m]+=c*y[m+1]
            for a,v in enumerate(y): num[a][0,j-1]=v/k
        o=1-sum(x for p,x in zip(pol,e) if p==c); fac=[(1,c-p,x) for p,x in zip(pol,e) if p!=c]
    s=num+[fmpq_mat(1,N) for _ in range(M-len(num))]
    s=s[:M]
    for a,b,x in fac:  # divide by (b + a t)^x
        a=fmpq(a); b=fmpq(b)
        for _ in range(x):
            s[0]=s[0]*(1/b)
            for i in range(1,M): s[i]=(s[i]-a*s[i-1])*(1/b)
    return o,s
def toarb(M): return arb_mat(M)
def local(c,K,s=0,kmin=0,Kex=4,Mg=None):
    """Returns (Y, Gm): Y[k][a] is N x P, Gm[k][a] is 1 x P (without the constant of G)."""
    if c is None: B0=-(R[0]+R[1]+R[4]+R[16]); lam={q:q for q in Q if q}; sg=-1
    else: B0=R[c]*1 if c in Q else fmpq_mat(N,N); lam={q:fmpq(-1)/(fmpq(c)-q) for q in Q if q!=c}; sg=1
    U={q:{} for q in lam}; Y={}; P=0; log=[]
    I=fmpq_mat(N,N)
    for i in range(N): I[i,i]=1
    def pad(M,P,arbm=False):
        if M.ncols()==P: return M
        X=(arb_mat if arbm else fmpq_mat)(M.nrows(),P)
        for i in range(M.nrows()):
            for j in range(M.ncols()): X[i,j]=M[i,j]
        return X
    Ra=None
    for k in range(kmin,K+1):
        ex=k<=Kex
        if k==Kex+1:
            Y={x:{a:toarb(pad(m,P)) for a,m in y.items()} for x,y in Y.items()}
            U={q:{a:toarb(pad(m,P)) for a,m in u.items()} for q,u in U.items()}; Ra={q:toarb(R[q]) for q in Q}; B0a=toarb(B0)
        prev=Y.get(k-1,{}); r={}
        for q in U:
            u={}
            l=lam[q] if ex else arb(lam[q] if c is None else fmpq(lam[q]))
            for a in set(U[q])|set(prev):
                m=None
                if a in U[q]: m=pad(U[q][a],P,not ex)
                if a in prev:
                    y=pad(prev[a],P,not ex)
                    if c is not None: y=y*(-1)
                    m=y if m is None else m+y
                u[a]=m*l
            U[q]=u
            for a,m in u.items():
                z=(R[q] if ex else Ra[q])*m
                if c is None: z=z*(-1)
                r[a]=z if a not in r else r[a]+z
        M=I*(fmpq(k)+fmpq(s))-B0
        dr=max(r) if r else -1
        if not ex:
            Mi=toarb(M.inv()); y={}; top=None
            for a in range(dr,-1,-1):
                z=r.get(a)
                if top is not None: w=top*(-(a+1)); z=w if z is None else z+w
                top=Mi*z; y[a]=top
            Y[k]=y; continue
        if M.det()!=0:
            if dr<0: continue
            Mi=M.inv(); y={}; top=None
            for a in range(dr,-1,-1):
                z=r.get(a)
                if top is not None: w=top*(-(a+1)); z=w if z is None else z+w
                top=Mi*z; y[a]=top
            Y[k]=y; continue
        T=I; nil=0; rk=N
        while True:
            T=T*M; r2=T.rank()
            if r2==rk: break
            rk=r2; nil+=1
        At=dr+nil; S=(At+1)*N; big=fmpq_mat(S,S+P)
        for a in range(At+1):
            for i in range(N):
                for j in range(N):
                    if M[i,j]!=0: big[a*N+i,a*N+j]=M[i,j]
                if a<At: big[a*N+i,(a+1)*N+i]=a+1
            if a in r:
                z=pad(r[a],P)
                for i in range(N):
                    for j in range(P): big[a*N+i,S+j]=z[i,j]
        E,rank=big.rref(); piv=[]; col=0
        for row in range(rank):
            while E[row,col]==0: col+=1
            piv.append(col); col+=1
        assert all(x<S for x in piv)
        free=[x for x in range(S) if x not in set(piv)]; P2=P+len(free); log.append((k,nil,len(free)))
        y={a:fmpq_mat(N,P2) for a in range(At+1)}
        for row,x in enumerate(piv):
            for j in range(P): y[x//N][x%N,j]=E[row,S+j]
            for h,f in enumerate(free):
                if E[row,f]!=0: y[x//N][x%N,P+h]=-E[row,f]
        for h,f in enumerate(free): y[f//N][f%N,P+h]=1
        Y[k]={a:m for a,m in y.items() if any(m[i,j]!=0 for i in range(N) for j in range(P2))}; P=P2
    # G
    o,g=gser(c,K+8); g=[toarb(x) if False else x for x in g]; Gm={}
    Yp={k:{a:(m if k<=Kex and Kex>=K else toarb(pad(m,P)) if k<=Kex else m) for a,m in y.items()} for k,y in Y.items()}
    ga=[toarb(x) for x in g]
    exact=Kex>=K
    for k in range(kmin+min(o,0),K+1+min(o,0)):
        r={}
        for j in range(len(g)):
            y=Yp.get(k-o-j)
            if y:
                for a,m in y.items():
                    z=(g[j] if exact else ga[j])*(pad(m,P) if exact else m); r[a]=z if a not in r else r[a]+z
        if not r: continue
        e=fmpq(k)+fmpq(s); y={}
        if e==0:
            for a,z in r.items(): y[a+1]=z*(fmpq(1,a+1) if exact else arb(fmpq(1,a+1)))
        else:
            top=None; ei=1/e if exact else arb(1/e)
            for a in range(max(r),-1,-1):
                z=r.get(a)
                if top is not None: w=top*(-(a+1)); z=w if z is None else z+w
                top=z*ei; y[a]=top
        Gm[k]=y
    return Y,Gm,P,log
