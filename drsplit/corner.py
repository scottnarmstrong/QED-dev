# corner a1->0 (UV), a2->inf (soft): ratio of two-loop density to product of one-loop asymptotics on different paths
import numpy as np
from math import gamma
d=4.3
def lg(lo,hi,n):
    x=np.linspace(np.log(lo),np.log(hi),n); w=np.full(n,x[1]-x[0]); return np.exp(x),w*np.exp(x)
def rainbow(a1,a2):      # inner photon a1 / electron x ; outer a2 / electrons b (weight b)
    x,wx=lg(a1*1e-9,60,1500); b,wb=lg(np.sqrt(a2)*1e-7,20*np.sqrt(a2)+60,1500)
    x=x[:,None];b=b[None]
    U=(a1+x)*(a2+b)+a1*x; A=x*x*(a2+b+a1)+b*b*(a1+x)+2*b*a1*x
    return wx@(b*U**(-d/2-1)*np.exp(-A/U))@wb/(a1**(-d/2)*2/d*a2**(-d/2)*gamma(1)/2)
def crossed(a1,a2):      # word 1212, photon1 covers e1,e2; photon2 covers e2,e3; UV block {1,e1,e2}, soft {2,e3}, weight e3
    x,wx=lg(a1*1e-6,60,170); z,wz=lg(np.sqrt(a2)*1e-5,20*np.sqrt(a2)+60,170)
    X,Y,Z=np.meshgrid(x,x,z,indexing='ij')
    m11=a1+X+Y;m22=a2+Y+Z;m12=Y;h1=X+Y;h2=Y+Z
    U=m11*m22-m12**2; F=(h1*h1*m22-2*h1*h2*m12+h2*h2*m11)/U
    g=Z*U**(-d/2-2)*np.exp(-F)
    # block: int dx dy (a1+x+y)^(-d/2-2)=a1^(-d/2)/((d/2+1)(d/2)); soft: a2^(-d/2-2) int z e^{-z^2/a2}=a2^(-d/2-1)/2
    return np.einsum('ijk,i,j,k',g,wx,wx,wz)/(a1**(-d/2)/((d/2+1)*(d/2))*a2**(-d/2-1)/2)
for name,f in(("rainbow",rainbow),("crossed",crossed)):
    for k in (.25,.5,1,2):
        print(name,"a1=a2^-%g"%k,["%.5f"%f(a**-k,a) for a in (1e2,1e4,1e6,1e8)],flush=True)
