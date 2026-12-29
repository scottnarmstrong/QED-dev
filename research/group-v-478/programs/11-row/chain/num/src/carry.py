"""carry.py: regular solutions at 0 carried to 1 and to -infinity; number of constants that satisfy the conditions there"""
import sys,time; sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/value/src'))
from locq import *
from ode import System,Fast
import mpmath as mp
mp.mp.dps=50; FAST=False
def tomp(a): return mp.matrix([[mp.mpc(mp.mpf(a[i,j].real.mid().str(60,radius=False)),mp.mpf(a[i,j].imag.mid().str(60,radius=False))) for j in range(a.ncols())] for i in range(a.nrows())])
def conditions(W):
    """rows C with C W = 0 (complete), by elimination with full pivoting on scaled columns"""
    n,w=W.rows,W.cols; A=W.copy()
    for j in range(w):
        m=max(abs(A[i,j]) for i in range(n))
        for i in range(n): A[i,j]/=m
    E=mp.eye(n); rows=list(range(n)); cols=list(range(w)); pv=[]
    while cols:
        b=max(((abs(A[i,j]),i,j) for i in rows for j in cols),key=lambda q:q[0]); p,i,j=b
        if p<mp.mpf(10)**(-20 if FAST else -35): break
        pv.append(p); rows.remove(i); cols.remove(j)
        for k in rows:
            f=A[k,j]/A[i,j]
            if f!=0:
                for l in cols: A[k,l]-=f*A[i,l]
                for l in range(n):
                    if E[i,l]!=0: E[k,l]-=f*E[i,l]
    C=mp.matrix(len(rows),n)
    for a,k in enumerate(rows):
        for l in range(n): C[a,l]=E[k,l]
    return C,(min(pv) if pv else 1),len(pv)
def rankc(C):
    """pivots of the condition matrix on the constants, null space"""
    r,c=C.rows,C.cols; A=C.copy()
    for i in range(r):
        m=max(abs(A[i,j]) for j in range(c))
        if m>mp.mpf(10)**-30:
            for j in range(c): A[i,j]/=m
    rows=list(range(r)); cols=list(range(c)); pv=[]; done=[]; nxt=mp.mpf(0)
    while rows and cols:
        p,i,j=max(((abs(A[i,j]),i,j) for i in rows for j in cols),key=lambda q:q[0])
        if p<mp.mpf(10)**(-17 if FAST else -25): nxt=p; break
        pv.append(p); rows.remove(i); cols.remove(j); done.append((i,j))
        for k in range(r):
            if k!=i:
                f=A[k,j]/A[i,j]
                if f!=0:
                    for l in range(c): A[k,l]-=f*A[i,l]
    N=mp.matrix(c,len(cols))
    for a,j in enumerate(cols):
        N[j,a]=1
        for i,l in done: N[l,a]=-A[i,j]/A[i,l]
    return pv,nxt,N
def study(ent,n,shell,need,verbose=True,sharp=True,ends=('one','inf'),name=None):
    global FAST; FAST=bool(name); ctx.prec=170 if FAST else 280; rt=.04 if FAST else .15; t0=time.time(); out={}; Z=Local(ent,n,0).exact(4); n0=Z.select(lambda i,k,l:k<0 or l>0 or k.q!=1,4); out['n0']=n0
    if verbose: print('  z=0: exponents',Z.ex,'sum',Z.total,'n0',n0,'saturated',Z.nsat,'%.0f s'%(time.time()-t0),flush=True)
    if n0==0: return out
    S=Fast(ent,n,name) if name else System(ent,n); path=(lambda U,p:S.carry(U,p)) if name else (lambda U,p:S.carry(S.carry(U,p[0],p[1]),p[1],p[2])); R=min([1e9]+[float(abs(r).mid()) for r in S.roots if float(abs(r).mid())>1e-9]+[Z.rad]); R=min(R,3.); za=acb(rt*R) if FAST else acb(0,.35*R); U=Z.value(za); far=max([1.]+[float(abs(r).mid()) for r in S.roots]); out['U']=(za,U); C=[]
    if 'one' in ends:
        O=Local(ent,n,1).exact(0); w=O.select((lambda i,k,l:k<0 or (k==0 and l>0 and shell[i])) if sharp else (lambda i,k,l:shell[i] and (k<0 or (k==0 and l>0))),0); x=min(rt*O.rad,rt); z1=1-acb(x); U1=path(U,[za,acb(.5,.3),z1]); tw=time.time(); W=O.value(acb(x)); c,mn,rk=conditions(tomp(W)); C.append(c*tomp(U1)); out['one']=w
        if verbose: print('  z=1: exponents',O.ex,'sum',O.total,'allowed',w,'smallest pivot',mp.nstr(mn,3),'rank',rk,'saturated',O.nsat,'(local values %.0f s)'%(time.time()-tw),'%.0f s'%(time.time()-t0),flush=True)
        pv,nx,N=rankc(C[-1]); out['left one']=N.cols
        if verbose: print('  after z=1: constants left',N.cols,'pivots',[mp.nstr(p,3) for p in pv],'next',mp.nstr(nx,2),flush=True)
    if 'inf' in ends:
        lim=max(need); O=Local(ent,n,'inf').exact(lim); w=O.select(lambda i,k,l:k<need[i] or k.q!=1,lim); r=rt*O.rad; zi=-1/acb(r); m1=acb(-.5*far,.8*far); U1=path(U,[za,m1,zi]); W=O.value(acb(r))
        if w: c,mn,rk=conditions(tomp(W))
        else: c,mn,rk=mp.eye(n),1,0
        C.append(c*tomp(U1)); out['inf']=w
        if verbose: print('  z=-inf: exponents',O.ex,'sum',O.total,'allowed',w,'smallest pivot',mp.nstr(mn,3),'rank',rk,'saturated',O.nsat,'%.0f s'%(time.time()-t0),flush=True)
        pv,nx,N=rankc(C[-1]); out['left inf']=N.cols
        if verbose: print('  after z=-inf alone: constants left',N.cols,'pivots',[mp.nstr(p,3) for p in pv],'next',mp.nstr(nx,2),flush=True)
    if len(C)==2:
        T=mp.matrix(C[0].rows+C[1].rows,n0)
        for a,c in enumerate(C):
            for i in range(c.rows):
                m=max(abs(c[i,j]) for j in range(n0)) or 1
                for j in range(n0): T[i+(C[0].rows if a else 0),j]=c[i,j]/(m if m>mp.mpf(10)**-30 else 1)
        pv,nx,N=rankc(T); out['left']=N.cols
        if verbose: print('  after both: constants left',N.cols,'pivots',[mp.nstr(p,3) for p in pv],'next',mp.nstr(nx,2),flush=True)
    out['N']=N; out['Z']=Z; return out
