"""int da1 da2 of X - T_C1 X, X = 2k1.k2[3,1,1] = [3,1,0]-[2,1,1]-[3,0,1]; T_C1 X = -p.k2[2,2,0] -> -J1 U2. Euclidean, d=4, photons e^{-a k^2}."""
import numpy as np, scal
from scal import lab
from numpy.polynomial.legendre import leggauss
from mpmath import mp
def run(L,n,m=None):
    if m: g,w=leggauss(m); scal.gx=(g+1)/2; scal.gw=w/2
    x,w=leggauss(n); x=x*L; w=w*L; A=np.exp(x)
    J=np.array([lab(2,0,0,a,1.)/max(lab(0,0,0,a,1.),1e-300) for a in A]) if 0 else np.array([float(scal.J(a)) for a in A]); U=np.array([float(scal.U(a)) for a in A])
    X=R=S=0
    for i,a in enumerate(A):
        for j,b in enumerate(A):
            W=w[i]*w[j]*a*b; l=lambda *k:lab(*k,a,b)
            p,q,r=l(3,1,0),l(2,1,1),l(3,0,1); X+=W*(p-q-r+J[i]*U[j])
            R+=W*(2*l(1,1,2)+2*l(2,0,2)-2*J[i]*J[j])/2*1.0 if 0 else W*(l(1,1,2)*2+l(2,0,2)*2-2*J[i]*J[j])/1
    return X,R
for L,n,m in ((8,22,60),(12,32,70),(16,42,80)):
    X,R=run(L,n,m); print('L',L,'n',n,'int(X-T_C1 X)=%.6f'%X,'pi^2/8=%.6f'%(np.pi**2/8),' ratio %.5f'%(X/(np.pi**2/8)),' 8*int(2[112]+[202]+[022]-2[220])=%.5f'%(8*R),flush=True)
