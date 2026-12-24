"""Lemma F, two soft photons: structure 1/(k1^2 k2^2 D1^2 D12 D2), d=4, sector a1>=a2, eps1=sqrt(a2/a1), eps2=1/sqrt(a2).
G(eps1,eps2) must be smooth, the mixed remainder G-G(0,.)-G(.,0)+G(0,0) = O(eps1 eps2)."""
import numpy as np
x,w=np.polynomial.legendre.leggauss(70); t=9*(x+1)/2; wt=9*w/2
T1,T12,T2=np.meshgrid(t,t,t,indexing='ij'); W=wt[:,None,None]*wt[None,:,None]*wt[None,None,:]
def G(e1,e2):
    # exponential tails ~exp(-t/eps) for eps~1 are cut at t=9: use eps<=0.3
    A=1+e1*e2*T1+e1*e1*e2*T12; C=1+e2*(T2+T12); O=e1*e2*T12; D=A*C-O*O; b1=T1+e1*T12; b2=T2+T12
    return float((W*T1*np.exp(-(C*b1*b1-2*O*b1*b2+A*b2*b2)/D)/D**2).sum())
g00=G(0,0); print('G(0,0)',g00,'(exact 1/4)')
for e1,e2 in ((.2,.2),(.1,.2),(.2,.1),(.1,.1),(.05,.1),(.1,.05),(.05,.05),(.02,.02)):
    m=G(e1,e2)-G(0,e2)-G(e1,0)+g00; print(e1,e2,'mixed/(e1 e2) = %.6f'%(m/(e1*e2)))
