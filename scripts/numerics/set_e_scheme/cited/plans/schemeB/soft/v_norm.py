"""Absolute normalization of c2_compare's V at d=4: int da V(a) = 8(d-1)(d-2) F_{2,1} = 48*2 = 96 (measure d^4k/pi^2), and kappa_bare(a) -> -1/a (a->0), +2/a (a->oo), i.e. minus the F1_1 density in the same convention."""
import sys; sys.path.insert(0,'QED-he6/plans/f3jcoef'); import trace2b as T
import numpy as np
from math import factorial
d=4; h=2; X,Wt=np.polynomial.legendre.leggauss(400)
def V(a):
    t=(X+1)/2; e=t/(1-t)*(1+a**.5); J=Wt/2*(1+a**.5)/(1-t)**2; w=1/(a+e); x=e*w; E=np.exp(-e*e*w); r=0
    for k,c in T.oneloop().items():
        l1,l2=k[0],k[2]; n=1-l1; cc=sum(float(q.p)/float(q.q)*d**int(m[0]) for m,q in c.to_dict().items())*(-1)**(l1+l2)
        M=lambda w,x:[1+0*w,h*w-x*x,(h*w-x*x)**2+h*w*w-2*w*x*x][n]
        r+=cc*(np.sum(J*w**h*E*e**(l2-1)/factorial(l2-1)*M(w,x)) if l2 else M(np.array(1/a),0.)*a**-h)
    return r
def kap(a):
    t=(X+1)/2; s=1+a**.5 if a>1 else a; e=t/(1-t)*s; J=Wt/2*s/(1-t)**2; w=1/(a+e); x=e*w; dl=a*x
    return np.sum(J*w**h*np.exp(-e*e*w)*((2-d)*(1-x)+2*dl*((2-d)*(1-x)+d)))
for a in (1e-4,1e-3,1e4,1e6): print('a',a,'a*kappa_bare',a*kap(a))
import mpmath as mp
mp.mp.dps=40; C=[(k[0],k[2],sum(mp.mpf(int(q.p))/int(q.q)*d**int(m[0]) for m,q in c.to_dict().items())*(-1)**(k[0]+k[2])) for k,c in T.oneloop().items()]
def Vm(a):
    def g(e,l1,xo=False):
        w=1/(a+e); x=e*w; n=1-l1; return [mp.mpf(1),h*w-x*x,(h*w-x*x)**2+h*w*w-2*w*x*x][n]*w**h*mp.exp(-e*e*w)
    s=mp.sqrt(a); r=mp.quad(lambda e:sum(c*g(e,l1)*e**(l2-1)/factorial(l2-1) for l1,l2,c in C if l2),sorted([0,a/10,a,s,1+s,10+3*s,60+12*s,200+30*s]))
    return r+sum(c*g(mp.mpf(0),l1) for l1,l2,c in C if not l2)
for lo,hi in ((-3,3),(-5,5)):
    y,wt=np.polynomial.legendre.leggauss(40); z=(y+1)/2*(hi-lo)+lo
    print('int V da over 10^',(lo,hi),mp.nstr(sum(mp.mpf(float(W*(hi-lo)/2))*mp.log(10)*Vm(mp.mpf(10)**float(t))*mp.mpf(10)**float(t) for W,t in zip(wt,z)),10))
