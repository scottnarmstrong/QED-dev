# One-loop F2 with internal mass M, photon mass lam, units e^2/8pi^2, m=1: V10=F, V11=dF/dM, V12=(1/2)d2F/dM2 (check of p10d small_lam.py)
from mpmath import mp, quad, mpf, diff, pi
mp.dps=30
def F(M,lam):
    f=lambda z:(1-z)*(4*M*z-2*z*(1+z))/((1-z)**2+(1-z)*(M**2-1)+z*lam**2)
    return quad(f,[0,0.5,1-lam,1])
for lam in (mpf('0.1'),mpf('0.01'),mpf('0.001')):
    V10=F(1,lam); V11=diff(lambda M:F(M,lam),1); V12=diff(lambda M:F(M,lam),1,2)/2
    print(float(lam),float(V10),float(V11),float(V12),float(lam*V12))
