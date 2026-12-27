"""All orders of solutions at an end: exact up to mex, then balls. extend(e, h, F, M): F = {m: {j: N x c}} exact; returns U = {k: {j: nr x c}} (arb)."""
import sys; 
from low import *
def extend(e,h,F0,G0,K0,M,c):
    """F0: exact orders of F up to mex; G0, K0: 1 x c constants of G and K (order z^0 of G, K); F to order M, then U."""
    mex=max(F0); m0=min(F0); st=e.st; A=lambda x: arb_mat(x); F={}; u={q:{} for q in e.lam}; I=eye(N); lam={q:arb(l) for q,l in e.lam.items()}
    for m in range(m0,M+1):
        fr={}
        for q in e.lam:
            x={}; o=u[q].get(m-st,{}); pv=F.get(m-st,{})
            for j in set(o)|set(pv):
                z=None
                if j in o: z=o[j]
                if j in pv: z=pv[j] if z is None else z+pv[j]
                x[j]=z*lam[q]
            u[q][m]=x; u[q].pop(m-2*st,None)
            for j,z in x.items(): add(fr,j,e.Ra[q]*z)
        if m<=mex: F[m]={j:A(z) for j,z in F0.get(m,{}).items()}; continue
        if not fr: continue
        Ai=A((I*fmpq(m)-e.M0).inv()); y={}; up=None
        for j in range(max(fr),-1,-1):
            z=fr.get(j)
            if up is not None: z=up*(-(j+1)) if z is None else z-up*(j+1)
            up=Ai*z; y[j]=up
        F[m]=y
    hh,g=e.g(M-m0+9); assert hh==h; g=[A(x) for x in g]; G={}
    for m in range(m0-h,M-h+1):
        f={}
        for r,gr in enumerate(g):
            if e.st==2 and r%2: continue
            for j,z in F.get(m+h-r,{}).items(): add(f,j,gr*z)
        G[m]=scalb(m,f)
        if m==0: add(G[m],0,G0)
    K={}
    if e.K:
        kg,kk=e.kser(M-m0+9)
        for m in range(m0-h,M-h+1):
            f={}
            for r in range(m-(m0-h)+1):
                for j,z in G.get(m-r,{}).items(): add(f,j,z*arb(kg[r]))
                for j,z in K.get(m-r,{}).items(): add(f,j,z*arb(kk[r]))
            K[m]=scalb(m,f)
            if m==0: add(K[m],0,K0)
    U={}
    for D_,row,s in ((F,1,0),(G,0,h),(K,N+1,h)):
        for m,y in D_.items():
            for j,z in y.items():
                T=U.setdefault(m+s,{})
                if j not in T: T[j]=arb_mat(N+1+(1 if e.K else 0),c)
                for a in range(z.nrows()):
                    for b in range(c): T[j][row+a,b]=z[a,b]
    return U
def scalb(m,f):
    if not f: return {}
    y={}
    if m==0:
        for j,z in f.items(): y[j+1]=z*arb(fmpq(1,j+1))
        return y
    up=None
    for j in range(max(f),-1,-1):
        z=f.get(j)
        if up is not None: z=up*(-(j+1)) if z is None else z-up*(j+1)
        up=z*arb(fmpq(1,m)); y[j]=up
    return y
def lowF(U,B,h,mu):
    """the exact F block on the basis B, and the constants of G and K"""
    F0={}
    for (m,j),d in U.items():
        x=fmpq_mat(N,B.ncols()); nz=False
        for i,r in d.items():
            if 1<=i<=N:
                v=fmpq_mat([r])*B
                for b in range(B.ncols()):
                    if v[0,b]!=0: x[i-1,b]=v[0,b]; nz=True
        if nz: F0.setdefault(m,{})[j]=x
    G0=fmpq_mat([U.get((h,0),{}).get(0,[fmpq(0)]*B.nrows())])*B; K0=fmpq_mat([U.get((h,0),{}).get(50,[fmpq(0)]*B.nrows())])*B
    return F0,G0,K0
