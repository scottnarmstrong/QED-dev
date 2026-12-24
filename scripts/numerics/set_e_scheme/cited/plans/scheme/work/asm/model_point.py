"""Bare one- and two-loop objects at d=4 with regulators (lam,Lam), unit m=1, x=alpha/4pi per loop. usage: model_point.py lam2 Lam2 OBJ n [n2]"""
from dens4 import *
import numpy as np, math
from fractions import Fraction
def de(n,hmax):
    t=np.linspace(-hmax,hmax,n); h=t[1]-t[0]; u=np.pi/2*np.sinh(t); X=1/(1+np.exp(-2*u)); Xc=1/(1+np.exp(2*u)); return X,Xc,h*np.pi/2*np.cosh(t)*2*X*Xc
def split(P):
    r={}
    for e,c in P.items(): r.setdefault(sum(e),{})[e]=c
    return r
def ev(P,al):
    pw=[{} for _ in al]; r=0.
    def g(i,k):
        if k not in pw[i]: pw[i][k]=al[i]**k
        return pw[i][k]
    for e,c in P.items():
        t=c
        for i,k in enumerate(e):
            if k: t=t*g(i,k)
        r=r+t
    return r
def integrand(D,al,ph,l2,L2):
    nl=len(ph); U=ev(D['U'],al); Phi=ev(D['F'],al)/U; base=U**(-2-D['mm'])/D['g']; sn=sum(D['nu']); s=0.
    for i,x in enumerate(al):
        if D['nu'][i]>1: base=base*x**(D['nu'][i]-1)
    for dg,P in split(D['N']).items():
        q=dg-nl*(2+D['mm'])+sn; v=base*ev(P,al); w=0.
        for m in range(2**nl):
            E=Phi; sg=1
            for i in range(nl):
                b=(m>>i)&1; E=E+(L2 if b else l2)*al[ph[i]]; sg*=-1 if b else 1
            assert q>=0,q
            w=w+sg*(-np.log(E) if q==0 else math.gamma(q)*E**(-q))
        s=s+v*w
    return s
def one(k,l2,L2,n=201):
    D=den('1a',k); X,Xc,w=de(n,3.6); return float(np.sum(w*integrand(D,[Xc,X],[0],l2,L2)))
def twob(k,l2,L2,n):
    D=den('2b',k); X,Xc,w=de(n,3.2); i,j,m=np.meshgrid(range(n),range(n),range(n),indexing='ij')
    al=[Xc[m]*Xc[i],X[m]*Xc[j],Xc[m]*X[i],X[m]*X[j]]; J=w[i]*w[j]*w[m]*X[m]*Xc[m]
    with np.errstate(all='ignore'): return float(np.nansum(integrand(D,al,[0,1],l2,L2)*J))
def twoa(k,l2,L2,n,nproc=8):
    import multiprocessing as M
    with M.Pool(nproc) as p: return sum(p.starmap(slab,[(k,l2,L2,n,m) for m in range(n)]))
def slab(k,l2,L2,n,m):
    D=den('2a',k); X,Xc,w=de(n,2.9); i,j,q=np.meshgrid(range(n),range(n),range(n),indexing='ij'); r=Xc[m]
    al=[r*Xc[q]*Xc[i],r*X[q]*Xc[j],r*Xc[q]*X[i],np.full(i.shape,X[m]),r*X[q]*X[j]]; J=w[i]*w[j]*w[q]*w[m]*r**3*X[q]*Xc[q]
    with np.errstate(all='ignore'): return float(np.nansum(integrand(D,al,[0,1],l2,L2)*J))
NORM={'p':48,'t':8,'S':1}
if __name__=='__main__':
    l2,L2=float(Fraction(sys.argv[1])),float(Fraction(sys.argv[2])); o=sys.argv[3]
    if o=='1':
        for k in ('p0','p1','p2','t0','t1','S0','S1'): print('1a',k,[one(k,l2,L2,n)/NORM[k[0]] for n in (101,201,401)],flush=True)
    else:
        g,k=o.split(':')
        for n in map(int,sys.argv[4:]): print(g,k,n,(twob if g=='2b' else twoa)(k,l2,L2,n)/NORM[k[0]],flush=True)
