"""F, F', j1: densities of PROOF-SOFT 10 against own numerators, exact at fixed a, d symbolic."""
from faces import *
N=8*(d-1)*(d-2); F=one_loop('p',0); Fp=scale(one_loop('p',1),-one)
dF=scale(plus(scale(soft(2,1),4*one),scale(soft(3,2),-2*(d-2))),N)                 # f[4x-2(d-2)x^2]V^-h, x=f/V
dFp=scale(soft(4,2),4*(d-3)*N)
F11=scale(one_loop('t',0),one*fmpq(1,8)); pp=d*H*(d*H-1); V1=E({('x',1):divmod(DG*(d-2)**2*H,pp)[0]}); S1=scale(soft(1,0),-4*one)
j1=plus(F11,scale(V1,-one),scale(S1,-one)); dj=plus(scale(soft(2,1),4*one),scale(soft(3,2),d-2),scale(soft(1,1),(d-2)**2*H),scale(damp(1,1),-(d-2)**2*H))
z=lambda a,b:plus(a,scale(b,-one))
print('F',not z(F,dF),"F'",not z(Fp,dFp),'j1 = F11 - V#1 - S1',not z(j1,dj)); print({k:str(divmod(v,DG)[0]) for k,v in z(Fp,dFp).items()})
