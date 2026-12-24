# non-empty domain for generic powers nu on ALL lines: sum v.nu < (d/2) h_U(v) for all v in cone h_A<=h_U ; versus regulators on photons only
import numpy as np
from scipy.optimize import linprog
from rays import polys,rays
from wordlist import words
rng=np.random.default_rng(2); d=4.
def lp(V,H,E,n,phonly):
    # maximise margin t: V.nu + t|v| <= d/2 H ; phonly: electrons nu=1 fixed
    A=np.hstack([V,np.abs(V).sum(1)[:,None]]).astype(float); b=d/2*H
    bd=[(None,None)]*n+([(1,1)] if phonly else [(None,None)])*(E-n)+[(None,1)]
    r=linprog(np.r_[np.zeros(E),-1],A_ub=A,b_ub=b,bounds=bd,method='highs'); return -r.fun,np.round(r.x[:-1],3)
for n in (2,3):
    for w in words(n):
        _,E,U,A=polys(w)
        if n==2: V=np.array([v for v in rays(''.join(map(str,w)))[4] if (A@np.array(v)).max()<=(U@np.array(v)).max()])
        else:
            V=np.vstack([rng.integers(-1,1,(20000,E)),rng.integers(0,2,(20000,E))*np.r_[np.full(n,2),np.ones(E-n,int)],rng.integers(-2,3,(40000,E))])
            V=np.unique(V,axis=0); V=V[np.abs(V).sum(1)>0]; V=V[(V@A.T).max(1)<=(V@U.T).max(1)]
        H=(V@U.T).max(1)
        a=lp(V,H,E,n,False); b=lp(V,H,E,n,True)
        print(''.join(map(str,w)),len(V),"all lines: margin %.3f nu="%a[0],a[1],"| photons only, electrons nu=1: margin %.3f"%b[0],flush=True)
