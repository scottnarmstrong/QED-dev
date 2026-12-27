"""The integral K of the vertex along the path (kstep), from the columns of chain.pkl."""
import sys; sys.argv=['x','420','700']; import pickle
from count import *; import numpy as np, math
K=420; 
C=pickle.load(open(STORE+'chain.pkl','rb')); mat=lambda x: arb_mat([[arb(y) for y in r] for r in x]); mid=lambda M: arb_mat([[x.mid() for x in r] for r in M.tolist()])
def kstep(c,a,b,V,Ka,nl=False):
    """K at b from K at a (row of 25), V = (G,F) at c+? : V at a."""
    F_=None if c==4 else frame(c,fmpq(a)-c,0,K,0,True) if c!=16 else hstack(frame(16,fmpq(a)-c,0,K,0,True),frame(16,fmpq(a)-c,fmpq(1,2),K,0,True,False))
    P_=toarb(ext(an(4)[0])) if c==4 else mid(F_.inv()*V); Gm=series(c,K,0,0)[1]; nc=V.ncols(); L=lambda M: arb_mat([[M[0,j] for j in range(M.ncols())]])
    np_=max(max((m.ncols() for d in Gm.values() for m in d.values())),1)
    g=[]
    top=arb_mat([[P_[i,j] for j in range(nc)] for i in range(np_)])
    N0=series(c,K,0,0)[2]; cst=arb_mat([[P_[N0,j] for j in range(nc)]])
    for k in range(K):
        m=Gm.get(k,{}).get(0); z=arb_mat(1,nc)
        if m is not None:
            m=toarb(m) if isinstance(m,fmpq_mat) else m; z=m*arb_mat([[P_[i,j] for j in range(nc)] for i in range(m.ncols())])
        g.append(mid(z+cst if k==0 else z))
    # 3 T^2 (T-4) K' = (T+2)(T-4) G - 6 T K, T = c+t
    q=fmpq_mat; c=fmpq(c)
    def pm(a,b):
        r=[fmpq(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]+=x*y
        return r
    A=[3*x for x in pm(pm([c,1],[c,1]),[c-4,1])]; Bg=pm([c+2,1],[c-4,1]); Bk=[6*c,fmpq(6)]
    def ser(k0,src):
        k_=[k0]
        for m in range(K-1):  # coefficient of t^m
            z=arb_mat(1,nc)
            if src:
                for i,x in enumerate(Bg):
                    if 0<=m-i: z+=g[m-i]*arb(x)
            for i,x in enumerate(Bk):
                if 0<=m-i: z-=k_[m-i]*arb(x)
            for i,x in enumerate(A):
                if i and 0<=m-i+1<=m: z-=k_[m-i+1]*arb(x*(m-i+1))
            k_.append(mid(z*(1/arb(A[0]*(m+1)))))
        return k_
    ev_=lambda s,t: sum((x*arb(t)**i for i,x in enumerate(s)),arb_mat(1,nc))
    if A[0]==0:  # c = 4: K analytic
        k_=[]
        for m in range(K):   # coefficient of t^m in A1 t K' ... 
            z=arb_mat(1,nc)
            for i,x in enumerate(Bg):
                if 0<=m-i: z+=g[m-i]*arb(x)
            if m: z-=k_[m-1]*arb(6)
            for i,x in enumerate(A):
                if i>=2 and m-i+1>=0: z-=k_[m-i+1]*arb(x*(m-i+1))
            k_.append(mid(z*(1/arb(A[1]*m+24))))
        return ev_(k_,fmpq(b)-c)
    one=arb_mat([[arb(1)]*nc]); p=ser(arb_mat(1,nc),True); h=ser(one,False); ta=fmpq(a)-c
    cf=arb_mat([[(Ka[0,j]-ev_(p,ta)[0,j])/ev_(h,ta)[0,j] for j in range(nc)]])
    r=ev_(p,fmpq(b)-c); hb=ev_(h,fmpq(b)-c); return mid(arb_mat([[r[0,j]+cf[0,j]*hb[0,j] for j in range(nc)]]))
