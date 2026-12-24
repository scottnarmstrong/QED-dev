"""Independent d=4 check of S2 - S1^2 / 2 after a common electron
parameter transformation. No project imports and no master integrals.
"""
import sympy as sp
from mpmath import mp
mp.dps=65

# Check pointwise identities behind S2.md, with exact rational algebra.
a,b,R,S,t,z=sp.symbols('a b R S t z',positive=True)
A,B=a+R,b+S
det=A*B-t**2
N=B*R**2+A*S**2-2*t*R*S
logf=-2*sp.log(det)-N/det
for q in [R,S]:
    x=a+R if q==R else b+S
    # Derivative of q^2 times the Gaussian, divided by the Gaussian.
    local=sp.diff(q*q,q)+q*q*sp.diff(logf.subs(t,0),q)
    assert sp.cancel(local-(2*q-2*q**3/x-2*q**2/x+q**4/x**2))==0
assert sp.cancel(sp.diff(logf,t).subs(t,0)-2*R*S/(A*B))==0
assert sp.cancel(sp.integrate(2*(R+S-t),(t,0,S))+R*(R-S)-R**2-S**2-R*S)==0
assert sp.cancel(N.subs({R:1,S:z})-(b+a*z*z+z*(1+z-2*t)))==0
print('coefficient, derivatives and projective denominator: exact checks passed')

def unsimplified(x):
    # Integrate in u after u=1+x-2t.
    a=1+x
    b=1-x
    return (mp.quad(lambda u: (a+u)*mp.log(a/u)/2,[b,a])+b*mp.log(a/b)-2*x)/(x*x)

def simplified(x):
    if x==1: return mp.mpf('.5')
    if x==0: return mp.mpf('0')
    if x < mp.mpf('.001'):
        # atanh(x)/x = 1 + sum_{j>=1} x^(2j)/(2j+1)
        series=sum(x**(2*j-2)/(2*j+1) for j in range(1,13))
        return x/2*(1+(1-x)**2*series)
    return (x*x-x/2+(1-x)**2*mp.atanh(x)/2)/(x*x)

for z0 in ('0.005','0.2','0.66','0.997'):
    val=mp.mpf(z0)
    assert abs(unsimplified(val)-simplified(val))<mp.mpf('1e-53')
Q=mp.quad(simplified,[0,mp.mpf('.001'),mp.mpf('.5'),mp.mpf('.99'),1])
D=8*(2*Q-2)
for label,v in [('one sector',Q),('constant',D),('difference from 8 - 2 pi^2',D-8+2*mp.pi**2)]:
    print(label,mp.nstr(v,48))
assert abs(D-8+2*mp.pi**2)<mp.mpf('1e-52')

# The representation test in V2CHECKS section 4, both photon orientations.
u=sp.symbols('u',real=True)
moment=sp.integrate((1+z-2*u),(u,0,z))+(1-z)**2/2
assert sp.cancel(moment-(1+z**2)/2)==0
for s in ('0.01','0.2','0.93'):
    x=mp.mpf(s)
    v=mp.quad(lambda t:(1+x-2*t)*mp.log((1+x)/(1+x-2*t)),[0,x])
    assert abs((v+(1-x)**2*mp.atanh(x)-x)/x**2-(simplified(x)-1))<1e-55
print('one orientation, integral of difference of joint-minus-nested:',
      mp.nstr((2*(Q-1)-1)/2,40))
assert abs((2*(Q-1)-1)/2+mp.pi**2/8)<mp.mpf('1e-52')

from edge_check import moments,atom
mp.dps=35
J=float(moments(1)[0])
print('a1=1, a2, a2^(3/2) times the discrepancy with 78 and 106 nodes')
for a2 in (1,10,100,10000):
    U=float(moments(a2)[1])
    def residual(n):
        y=atom(0,3,1,a2,1,n)-atom(1,3,0,a2,1,n)+atom(1,2,1,a2,1,n)
        return (y/a2-J*U)*a2**1.5
    v,w=residual(78),residual(106)
    assert abs(v-w)<1.e-10 and v<0
    print('%d %.11f %.11f'%(a2,v,w))
print('limit',mp.nstr(-J*mp.sqrt(mp.pi)/4,11))
