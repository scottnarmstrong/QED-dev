"""The exact low orders of the solutions at an end: x U' = A(x) U, U_i = x^p_i Y_i, p = h for G and K. Conditions (limit of x^-h f.U exists), the
rational subspace, its lattice, the true parameters. usage: low.py end mu"""
import sys; 
sys.argv,ARG=['x'],sys.argv
from flint import ctx; ctx.prec=1100
from endrows import *
from endrows import widen
from flint import fmpz,fmpz_mat
import pickle,time
from place import STORE as H
t0=time.time(); say=lambda *a: print('%4.0fs'%(time.time()-t0),*a,flush=True)
def low(end,mu):
    """U[m][j] (exact, nr x P) for m < mu, and p, h, f"""
    e=End(end); h=3 if end=='inf' else 4; m0=-1 if end=='inf' else 0
    X,P=primal(e,m0,mu+1); nr=N+1+(end=='inf'); p=[h]+[0]*N+([h] if end=='inf' else []); f=50 if end=='inf' else 0
    U={}
    for m,y in X.items():
        for j,z in y.items():
            for i in range(nr):
                r=[z[i,b] for b in range(P)]
                if any(x!=0 for x in r):
                    k=m+p[i]
                    if k<mu: U.setdefault((k,j),{})[i]=r
    return e,U,P,nr,p,h,f
def nullspace(rows,P):
    A=fmpq_mat(len(rows),P,[x for r in rows for x in r]); E,rk=A.rref(); piv=[]; c=0
    for i in range(rk):
        while E[i,c]==0: c+=1
        piv.append(c); c+=1
    fr=[c for c in range(P) if c not in set(piv)]; M=fmpq_mat(P,len(fr))
    for q,x in enumerate(fr):
        M[x,q]=1
        for i,c in enumerate(piv): M[c,q]=-E[i,x]
    return M,rk
if __name__=='__main__':
    end=ARG[1]; mu=int(ARG[2]); e,U,P,nr,p,h,f=low(end,mu); say(end,'parameters',P,'orders',sorted(U))
    neg=[r for (m,j),d in U.items() if m<0 for r in d.values()]; con=[d[f] for (m,j),d in sorted(U.items()) if f in d and (m<h or (m==h and j>0))]
    B,rk=nullspace(con,P); B2,rk2=nullspace(con+neg,P); say('conditions',rk,'with no negative powers',rk2,'free',B.ncols(),B2.ncols())
    # all other low orders on the subspace
    for (m,j),d in sorted(U.items()):
        z=[i for i,r in d.items() if any(x!=0 for x in (fmpq_mat([r])*B).entries())]; print('  order',m,'log',j,'functions',len(z),z if len(z)<6 else '')
