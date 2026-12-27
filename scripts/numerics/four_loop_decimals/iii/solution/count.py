"""Count of the free constants: solutions of the final system that are analytic at 1, 4, 16, with G -> 0 at infinity, G continuous at 0
with given G(0), and the start rows K. Balls of ctx.prec bits; the local conditions are exact. All numbers are in the frame:
50 unknowns = coefficients at T = 4 (analytic solutions) and the constant of G."""
import sys; import pickle
from local import *
ctx.prec=int(sys.argv[2])
def zero(m): return all(m[i,j]==0 for i in range(m.nrows()) for j in range(m.ncols()))
def null(rows,P):
    if not rows: 
        M=fmpq_mat(P,P)
        for i in range(P): M[i,i]=1
        return M
    A=fmpq_mat(len(rows),P,[x for r in rows for x in r]); E,rk=A.rref(); piv=[]; c=0
    for i in range(rk):
        while E[i,c]==0: c+=1
        piv.append(c); c+=1
    fr=[c for c in range(P) if c not in set(piv)]; M=fmpq_mat(P,len(fr))
    for h,f in enumerate(fr):
        M[f,h]=1
        for i,c in enumerate(piv): M[c,h]=-E[i,f]
    return M
def rowsof(m): return [[m[i,j] for j in range(m.ncols())] for i in range(m.nrows())]
CA={}
def series(c,K,s,kmin):
    if (c,s) not in CA: CA[c,s]=local(c,K,s=s,kmin=kmin)
    return CA[c,s]
def frame(c,t,s,K,kmin,nolog=False,half=True):
    """50 x (P+1) matrix of (F, G) at c + t (or T = 1/t), last column the constant of G (s = 0). nolog: leave out the terms with
    logarithms (for products with analytic solutions). half: with the factor sqrt t."""
    Y,Gm,P,_=series(c,K,s,kmin); t=arb(t); L=None if nolog else t.log()
    def total(M,rows):
        S={}
        for k in range(min(M),max(M)+1):
            for a,m in M.get(k,{}).items():
                if a and nolog: continue
                m=m if isinstance(m,arb_mat) else toarb(m)
                if m.ncols()<P: m=arb_mat([[m[i,j] if j<m.ncols() else arb(0) for j in range(P)] for i in range(rows)])
                z=m*(t**k); S[a]=z if a not in S else S[a]+z
        T=arb_mat(rows,P)
        for a,z in S.items(): T+=z*(L**a if a else arb(1))
        return T*(t.sqrt() if s and half else arb(1))
    f=total(Y,N); g=total(Gm,1) if Gm else arb_mat(1,P)
    X=arb_mat([[g[0,j] for j in range(P)]+([arb(1)] if s==0 else [])]+[[f[i,j] for j in range(P)]+([arb(0)] if s==0 else []) for i in range(N)])
    return X
def reg(c,a,b,K):
    """Transport (F,G) from a to b with a regular centre c."""
    A=frame(c,fmpq(a)-c,0,K,0,True); B=frame(c,fmpq(b)-c,0,K,0,True); return B*A.inv()
def hstack(*M):
    X=arb_mat(M[0].nrows(),sum(m.ncols() for m in M)); o=0
    for m in M:
        for i in range(m.nrows()):
            for j in range(m.ncols()): X[i,o+j]=m[i,j]
        o+=m.ncols()
    return X
def an(c,K=5):
    """Exact basis of the parameters of the analytic solutions at c (sector 0)."""
    Y,Gm,P,_=local(c,K,Kex=K); rows=[]
    for k,y in Y.items():
        for a,m in y.items():
            if a: rows+=rowsof(m)
    for k,y in Gm.items():
        for a,m in y.items():
            if a or k<0: rows+=rowsof(m)
    return null(rows,P),P
def ext(M):  # with the constant of G
    X=fmpq_mat(M.nrows()+1,M.ncols()+1)
    for i in range(M.nrows()):
        for j in range(M.ncols()): X[i,j]=M[i,j]
    X[M.nrows(),M.ncols()]=1; return X
