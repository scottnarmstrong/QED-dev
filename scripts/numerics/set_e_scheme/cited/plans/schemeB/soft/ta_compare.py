"""Laptop T_A (SETE-MARGINS-SHARP section 1) minus (D2) of plans/scheme/ROUTE.md 6a, as polynomials; symbols Eo=e^{-V x^2}=e^{-e^2 w}, Sh=e^{-a_A}."""
from sympy import *
d,w,x,c0,c1,G,Eo,Sh=symbols('d w x c0 c1 G Eo Sh')
f=2+(d**2-4)*x/2; rho=x*(2-x)*(2+(d-2)*x); s=(d+2)*x-4; M=((d+2)*c0+4*c1)/((d+2)*(d-1)); N=(M-c0)/4; c=(d-2)**2/(4*(d-1)); Ins=M/2+c*G
L=w*(c0+c1*x); IA=(M+(d-2)**2/(2*(d-1))*G)/2
lap=Sh*L+((f*w+rho)*Eo-f*w*Sh)*IA; D2=Ins*(w*f+rho)*Eo+w*(N*s-c*G*f)*Sh
print('I_A - Ins =',simplify(IA-Ins),'| L_A - u[(M/2)f+N s] =',simplify(L-w*(M/2*f+N*s)))
for n,t in (('Eo',Eo),('Sh',Sh)): print('coefficient of',n,': laptop - (D2) =',simplify(expand(lap).coeff(t)-expand(D2).coeff(t)))
