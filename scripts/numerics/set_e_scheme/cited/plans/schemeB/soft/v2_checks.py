"""Checks for PROOF-SOFT-v2.md. Own code; formulas marked (Astra) come from plans/astra3 and are re-verified here."""
import numpy as np, sympy as sp, mpmath as mp
from math import gamma
# 1. F' density for complex d (Astra, LIMITS section 2)
d,a,al,x,M=sp.symbols('d a alpha x M',positive=True); V=a+al; X=al/V; h=d/2; z=1-x
P=2*((2-d)*z**2+d*M*z-(d-4)*M-(6-d)*z)
br=sp.expand((sp.diff(P,M)-2*al*P).subs(M,1)); E=V**(-h)*sp.exp(-V*X**2)
lhs=al*E*br.subs(x,X)-sp.diff(4*al**2*E,al); rhs=4*(d-3)*al**2*X**2*E
print('1 dF/dM density - d/dalpha[4 alpha^2 ..] - 4(d-3)alpha^2x^2 .. =',sp.simplify(sp.together((lhs-rhs)/E)),'| P(1,x) =',sp.factor(P.subs(M,1)))
for dd in (4,3.7,4.3+0.2j):
    v=mp.quad(lambda xx:4*(dd-3)*mp.gamma(4-dd/2)*xx**(dd-4),[0,1]); print('   int F\' at d =',dd,mp.nstr(v,10),' 4 Gamma(4-d/2) =',mp.nstr(4*mp.gamma(4-mp.mpmathify(dd)/2),10))
# 2. sharp row constants: W, Q, L0 at fixed b
b=sp.Integer(1); H=sp.symbols('H',positive=True)   # h=H>1, b=1
I=lambda n,m:sp.gamma(m+1)*sp.gamma(n-m-1)/sp.gamma(n)   # int alpha^m (1+alpha)^(-n)
D=2*H; f0=2; f1=(D**2-4)/2; L0=2*I(H+1,1)+f1*I(H+2,2); W=(D-2)*I(H+1,0); Q=D*I(H,0); s0=(D+2)*I(H+2,2)-4*I(H+1,1)
print('2 Q-W-L0 =',sp.simplify(sp.gammasimp(Q-W-L0)),'| W/L0-(d-2)^2/(4(d-1)) =',sp.simplify(sp.gammasimp(W/L0-(D-2)**2/(4*(D-1)))),'| int s_d =',sp.simplify(sp.gammasimp(s0)))
# 3. two-soft labels: numerical densities [i,j,k] and the overlap T_C applied to the full D letter
X_,W_=np.polynomial.legendre.leggauss(90)
def ax(s):
    t=(X_+1)/2; return s*t/(1-t)*1.0, W_/2*s/(1-t)**2
def lab(i,j,k,a1,a2,dd):
    s1,s2=a1**.5+.5,a2**.5+.5; axs=[]
    for n,s in ((i,s1),(j,s2),(k,s2)):
        if n: u,w=ax(s); axs.append((u,w*u**(n-1)/gamma(n)))
        else: axs.append((np.array([0.]),np.array([1.])))
    r,s,t=np.meshgrid(*[q[0] for q in axs],indexing='ij'); w=np.einsum('i,j,k->ijk',*[q[1] for q in axs])
    A,B,C=a1+r+t,t,a2+s+t; det=A*C-B*B; u,v=r+t,s+t; Ph=(C*u*u-2*B*u*v+A*v*v)/det
    return float(np.sum(w*det**(-dd/2)*np.exp(-Ph)))
def JU(a_,dd):
    f=lambda n,m:mp.quad(lambda q:q**n*(a_+q)**(-dd/2-m)*mp.exp(-q*q/(a_+q)),[0,1,1+mp.sqrt(a_),5+5*mp.sqrt(a_),mp.inf]); return float(f(1,0)),float(f(2,1))
for dd in (4.0,3.8):
    a2=1.0; J2,U2=JU(a2,dd)
    for a1 in (1e2,1e4,1e6):
        q=lambda i,j,k:lab(i,j,k,a1,a2,dd); J1,U1=JU(a1,dd)
        pair1=q(3,0,1)-q(3,1,0); B=2*(q(2,1,1)+q(1,1,2)+q(1,2,1))+2*pair1+q(2,0,2)+2*(q(0,3,1)-q(1,3,0))+q(0,2,2)
        n=a1**(dd/2-1)
        print('3 d',dd,'a1 %.0e'%a1,'h pair/J1 = %.6f, -2... target -(J2-U2) = %.6f'%(pair1/J1,-(J2-U2)),'| a1^(d/2-1)*(B-J1J2) = %.6f'%(n*(B-J1*J2)),'| minus T_C(T_D): %.6f'%(n*(B-J1*J2-2*J1*U2-2*U1*J2)))
# 4. one-soft constants C_{0,n}=Gamma(n/2)/(2 Gamma(n))
for n in (2,3,4):
    a_=1e8; g=mp.quad(lambda t:t**(n-1)*(1+t/mp.sqrt(a_))**-2*mp.exp(-t*t/(1+t/mp.sqrt(a_))),[0,1,3,10,40]); print('4 n',n,mp.nstr(g/mp.gamma(n),8),mp.nstr(mp.gamma(mp.mpf(n)/2)/2/mp.gamma(n),8))
# 5. j1 = 9/2 (Astra's density at d=4)
print('5 j1 =',mp.nstr(mp.quad(lambda q:(4*q*q+2*q**3)/q**2+2*q*mp.log((1-q)/q**2),[0,.5,1]),12))
# 6. partial fractions
x1,x2=sp.symbols('x1 x2'); s=x1+x2
print('6',sp.simplify(2*(1/(x1**2*s*x2)+1/(x1*s**2*x2)+1/(x1*s*x2**2))+2/(x1**3*s)+2/(x2**3*s)+1/(x1**2*s**2)+1/(x2**2*s**2)-2/(x1**3*x2)-2/(x1*x2**3)-1/(x1**2*x2**2)))
