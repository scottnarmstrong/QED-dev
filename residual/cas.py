"""Scheme dependence of the finite constants of the ring identity (section 5), one loop computed, two loop symbolic."""
import sympy as sp
L,rA,rM=sp.symbols('L rho_A rho_M')       # L: 1/eps or log Lambda^2 ; rho: scheme constant per Ward class (per unit pole)
fv,fw,fY,fm=sp.symbols('f_v f_w f_Y f_m')  # scheme-independent finite parts
c=sp.Symbol('c')                           # common pole of v1 and w1 (Ward)
v1=c*(L+rA)+fv; w1=c*(L+rA)+fw; Y=3*(L+rM)+fY; m1=3*(L+rM)+fm; q1=Y+w1
t1=sp.expand(2*(w1-v1)); mu1=sp.expand(m1-q1+w1)
print('t1 =',t1,'   mu1 =',mu1,'   (no L, no rho: one-loop constants are scheme independent given the computed per-pole ratios)')
v2,w2,q2,m2=sp.symbols('v2 w2 q2 m2')
t2=sp.expand(2*(w2-v2)+7*v1**2-12*v1*w1+5*w1**2); mu2=sp.expand(m2-q2+w2+w1**2-w1*q1+2*v1*(q1-w1))
print('t2 - 2(w2-v2) =',sp.factor(t2-2*(w2-v2)))
print('mu2 - (m2-q2+w2) =',sp.collect(sp.expand(mu2-(m2-q2+w2)),[L,rA,rM]))
