import pickle
from mpmath import *
exec(open('QED-he6/plans/scheme/work/asm/poles.py').read().split('def lau')[0])
n=len(es); ex=lambda v,m=n:fsum(v[i]*fprod(es[j]/(es[j]-es[i]) for j in range(m) if j!=i) for i in range(m))
o=[];s=[];j1s=[]
for e,w in zip(es,W):
    d=4-2*e; g=gamma(1+e); J22,J31,J121,J112,J211=w[6:]; J12=J1(1,2,d)/g; J13B=J1(1,3,d)*J1(1,1,d)/g**2; m1=(3-2*e)/(e*(1-2*e)); S1=-4*J12
    gA=gamma(d/2)*gamma(2-d/2)*gamma(4-d)/g**2; gB=gamma(2-d/2)**2/g**2; V1=2*(d-2)/d/e; V2=(4*(d**2-5*d+10)*gA+2*(d**3-11*d**2+40*d-52)*gB)/(d*(d-2)*(d-3))
    z2=mpf(9)/2/e**2+mpf(51)/4/e+mpf(433)/8-24*zeta(3)+16*pi**2*log(2)-13*pi**2
    K12=m1**2-z2-V2-V1*m1+V1**2; L=16*(J22+J121+J112+J211)+32*(J31-J13B); Bp=-J12+1/(1-2*e); TCL=48*J12**2+32*J12*Bp; S2=L+S1**2-TCL
    o.append(K12-S1*(m1-V1-S1)-S2); s.append(S2-2/e**2)
j2=ex(o); print('j2* =',nstr(j2,20),nstr(ex(o,n-1),20)); s2=ex(s); print('S2 - 2/eps^2 ->',nstr(s2,20))
for nm,v in (('S2c',s2),('j2',j2),('K-part',j2+s2)): print(nm,pslq([v,1,pi**2,zeta(3),pi**2*log(2)],maxcoeff=20000,maxsteps=100000,tol=mpf(10)**-13))
a2=-31+20*pi**2/3-8*pi**2*log(2)+12*zeta(3); y2=(39-37*pi**2-72*zeta(3)+48*pi**2*log(2))/6
c=(-mpf(9)/2*a2-2*j2+4*y2)/64; S=mpf('0.904979269167495'); print('a2',nstr(a2,15),'y2',nstr(y2,15),'c sharp =',nstr(c,16),' 64c =',nstr(64*c,16),' sum fin sharp =',nstr(S-c,14)); D=mpf('-143.943809509')/64; print('c pilots =',nstr(c+D,14),' sum fin pilots',nstr(S-c-D,14))
