"""Quadrature of the one-loop formulas. No reused project code."""
from mpmath import mp
mp.dps=40
def f(z):
    # Taylor coefficients of the integrand at M=1 in p10d units
    def f012(x):
        q = x*x+(1-x)*z*z
        a = 2*x*(1-x)/q
        b = x/q
        return a*x, 2*a*(1-b*x), a*(4*b*b*x-b*x-4*b)
    grid = [0,z,mp.sqrt(z),1] if z<1 else [0,mp.mpf('0.5'),1]
    return [mp.quad(lambda x:f012(x)[n],grid) for n in range(3)]
def mass(L):
    return mp.quad(lambda x:(1+x)*mp.log1p((1-x)*L**2/x**2),[0,.5,1])
def show(*items):
    print(' '.join(mp.nstr(y,18) for y in items))
L=mp.mpf(1000)
pv=f(L)
print('V10 V11 V12 lam*V12, Pauli-Villars L=1000')
for j in (1,2,3,4,6,8):
    z=mp.mpf(10)**(-j)
    vals=[x-y for x,y in zip(f(z),pv)]
    show(*vals,z*vals[2])
print('asymptotic lambda*V12, limiting -mu, large-L approximation')
show(-mp.pi/2,mass(L),3*mp.log(L)+mp.mpf('0.75'))
m=mp.mpf('1.3')
e=mp.mpf('0.9')
L=4/m
F=1-f(L)[0]
s=mass(L)
c=mp.pi*(F-s)
print('F, mass, predicted lambda*rainbow V21, predicted mgamma*(m^8 twoPv/i) in PLAN2 conventions')
show(F,s,c, m*e*(e**2/(8*mp.pi**2))**2*c)
