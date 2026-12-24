"""One-loop objects of (LOW) in closed Feynman form (units x=alpha/4pi), against the density values of totm.out, and their limits."""
import mpmath as mp
mp.mp.dps=20
def Q(y,l2): return y*y+l2*(1-y)
def I(f,l2):
    l=mp.sqrt(l2); return mp.quad(f,sorted({mp.mpf(0),min(l/3,mp.mpf(1)/9),min(l,mp.mpf(1)/3),min(10*l,mp.mpf(9)/10),mp.mpf(1)}))
def objs(l2,L2):
    d=lambda y:1/Q(y,l2)-1/Q(y,L2)
    F=I(lambda y:4*y*y*(1-y)*d(y),l2)
    Fp=I(lambda y:8*y*(1-y)**2*(l2/Q(y,l2)**2-L2/Q(y,L2)**2),l2)
    F11=I(lambda y:2*y*mp.log(Q(y,L2)/Q(y,l2))+2*y*(y*y+2*y-2)*d(y),l2)
    j1=I(lambda y:2*y*mp.log(Q(y,L2)/Q(y,l2))+2*y*y*(2+y)*d(y),l2)-mp.log((1+L2)/(1+l2))
    m1=I(lambda y:2*(1+y)*mp.log(Q(y,L2)/Q(y,l2)),l2)
    J12=I(lambda y:y*d(y),l2)
    return dict(F=F,Fp=Fp,F11=F11,m1=m1,j1=j1,j1chk=F11-mp.log((1+L2)/(1+l2))+4*J12)
l2,L2=mp.mpf(121)/169,mp.mpf(1600)/169
print('point',{k:mp.nstr(v,12) for k,v in objs(l2,L2).items()})
for a,b in ((.1,100),(.01,1000),(.001,1e4),(1e-4,1e5)): print(a,b,{k:mp.nstr(v,9) for k,v in objs(mp.mpf(a)**2,mp.mpf(b)**2).items()})
