"""F' = dF/dM at M=1 (one mass insertion, one loop, d=4) as ONE electron-integrated density in the photon parameter a:
g(a) = int_0^inf dB 4 a B/(a+B)^3 (1 - B^2/(a+B)) exp(-B^2/(a+B));  from F = int dt t N/Delta, a=s(1-t), B=s t, N=4Mz-2z(1+z)."""
import numpy as np
x,w=np.polynomial.legendre.leggauss(400)
def g(a):
    top=9*np.sqrt(a)+60.; u=(x+1)/2; B=top*u**2; J=top*2*u*w/2; s=a+B; e=B*B/s
    return float((J*4*a*B/s**3*(1-e)*np.exp(-e)).sum())
for a in (1e-4,1e-2,1.,1e2,1e4,1e6): print('a=%g g=%.10g a^{3/2}g=%.8f'%(a,g(a),g(a)*a**1.5))
def V(lam):
    s=0; L=np.linspace(-40,34,149)
    y,v=np.polynomial.legendre.leggauss(12)
    for lo,hi in zip(L,L[1:]):
        for yi,vi in zip(y,v): u=lo+(hi-lo)*(yi+1)/2; a=np.exp(u); s+=vi*(hi-lo)/2*g(a)*a*np.exp(-lam**2*a)
    return s
for lam in (0.1,0.01,0.001,0.): print('lam',lam,'int g R =',V(lam))
print('v12_check V11: 1.6337138, 1.9548211, 1.9953162; limit 2')
