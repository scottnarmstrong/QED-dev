# one loop, label J(1,3): regional value with a photon regulator only, against Z(s0)=closed form.
# a>1: a=eps^-2, x=y/eps: f da = eps^(d-6) * phi(eps,y) dy * 2 d eps, phi=y^2/2 (1+eps y)^(-d/2) exp(-y^2/(1+eps y)); expansion in eps subtracted INSIDE the integrand
from mpmath import *
mp.dps=20
for d in(mpf(4)-sqrt(2)/10,mpf(4)+sqrt(2)/10,mpf('3.9')):
    f=lambda a:quad(lambda x:x*x/2*(a+x)**(-d/2)*exp(-x*x/(a+x)),[0,sqrt(a),5*sqrt(a)+5,20*sqrt(a)+60,inf])
    phi=lambda e,y:y*y/2*(1+e*y)**(-d/2)*exp(-y*y/(1+e*y)); p0=lambda y:y*y/2*exp(-y*y); p1=lambda y:y*y/2*exp(-y*y)*(-d/2*y+y**3)
    F=lambda e:quad(lambda y:phi(e,y),[0,2,6,20,80,200])
    c0=quad(p0,[0,3,12]);c1=quad(p1,[0,3,12])
    # int_0^1 2 e^(d-6) (F-c0-c1 e) de + continued c-terms; split at e0, below e0 use c2,c3,c4 from the Taylor series
    co=taylor(lambda e:quad(lambda y:phi(e,y) if y<40 else 0,[0,2,6,14]),0,6)
    e0=mpf('0.02'); hi=quad(lambda e:2*e**(d-6)*F(e),[e0,.1,.3,1])+sum(2*co[j]*e0**(d-5+j)/(d-5+j) for j in range(7))
    lo=quad(lambda u:f(exp(-u))*exp(-u),[0,2,8,30])
    print('d',nstr(d,8),'regional',nstr(lo+hi,10),'closed',nstr(gamma(4-d/2)/2/(d-5),10),'| a<1',nstr(lo,8),'a>1',nstr(hi,8),'c0,c1 check',nstr(co[0]-c0,3),nstr(co[1]-c1,3),flush=True)
