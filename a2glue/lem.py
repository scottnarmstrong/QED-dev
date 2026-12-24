"""numerical check of the elementary inequalities used (random, 2e5 points, log-uniform 10^+-6, double precision with slack 1e-9)"""
import numpy as np
r=np.random.default_rng(1); a0,a1,e3,e4,e5=10**r.uniform(-6,6,(5,200000)); 
S=a0+e3; t=a1+e4+e5; s=a1+e5; tb=a0+e3+e4; U=t*S+e4*s; y0=(e3*t+e4*a1)/U; y1=(e5*tb+e4*a0)/U; E=(e3+e4)*y0+(e4+e5)*y1; g=e4+e5; th=E-e3**2/S; sl=1e-9*(1+E)
print('theta<=g',np.all(th<=g+sl),' theta>=g^2/(2tA)',np.all(th>=g*g/(2*t)-sl),' control theta>=g^2/tA fails at',int(np.sum(th<g*g/t-sl)))
print('E0>=half sum',np.all(E>=.5*(e3**2/S+g*g/(2*t)+e5**2/s+(e3+e4)**2/(2*tb))-sl), ' y in [0,1]',np.all((y0<=1+1e-12)&(y1<=1+1e-12)))
print('y0-z0 identity',np.max(np.abs((y0-e3/S)-e4*(a0*a1-e3*e5)/(U*S))),' r11-1/tA identity rel',np.max(np.abs((tb/U-1/t)/(e4**2/(U*t))-1)[e4**2/(U*t)*t>1e-6]))
import mpmath as mp
for i in range(3000):
    p=mp.mpc(2+r.uniform(-.1,.1),r.uniform(-.1,.1)); x=mp.mpf(10)**r.uniform(-6,0)
    assert abs(1-x**p)<=abs(p)*(1-x)*(1+mp.mpf(10)**-10)
print('|1-x^p|<=|p|(1-x) ok')
