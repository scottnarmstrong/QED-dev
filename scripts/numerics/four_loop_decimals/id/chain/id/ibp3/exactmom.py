"""Exact first Taylor coefficients of the moments, printed as a table (exactmom.log)."""
from phys import *
ctx.cap=13;ctx.dps=80
E=Q([0,1]); N=12
z=[v[2] for v in moments(N,E,0,0,0)]
C=[[v[2]-r for r,v in zip(z,moments(N,E,*b))] for b in ((1,0,0),(0,1,0),(0,1,1))]
for j,n in [(2,4),(7,5)]:
 t,p,_=series(3,N+1,E,{k:E**2*int(j==k) for k in (0,2,7)})
 assert all(v.prec>p+5-n and all(v[m]==0 for m in range(p+6-n)) for v in t)
print('n rational zeta3 pi^2 pi^2*log2 moment')
M=[]
for i,(a,b,c,d1) in enumerate(zip(z,*C)):
 m=a+arb(3).zeta()*b+arb.pi()**2*(c+(d1-c)*arb(2).log())
 print(i,a,b,c,d1-c,m.str(28));M.append(m)
print('m0-m1',M[0]-M[1]);print('H2',M[0]*M[2]-M[1]**2)
