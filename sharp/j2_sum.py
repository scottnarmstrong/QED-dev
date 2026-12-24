"""DR check (d = 4-2 eps, mpmath): sum over f2a+f2b of the soft letters = raw factor * (S1 (F11 - V1#), L, T_C L)."""
import sys; from fractions import Fraction as Q
E_=Q(sys.argv[1]); d=4-2*E_
from objs import *; import mpmath as mp; mp.mp.dps=50; from collections import defaultdict
D=mp.mpf(d.numerator)/d.denominator; g=mp.gamma; ev=lambda c:sum(mp.mpf(z)*D**i for i,z in enumerate(c)); sg=lambda l:(-1)**(sum(l)%2)
def J(a,b): # int d^dk/pi^{d/2} (k^2)^-a (k^2-2pk)^-b, Euclid, p^2=-1
    return mp.mpf(0) if b<=0 else g(a+b-D/2)*g(D-2*a-b)/(g(b)*g(D-a-b))
UV=g(2-D/2)/(D/2-1)            # int 1/(k^2 (k^2+1)) : sharp value of every UV-critical label
T=lambda x:numer('t',tokens(x),*geo(x))
n1=T('1'); F11=sum(sg(l)*ev(c)*J(l[0],l[3]) for l,c in n1)/8; V1=2*(D-2)/D*g(2-D/2)
print('eps',float(E_),'F11 raw/8',mp.nstr(F11,12),'V1#',mp.nstr(V1,12),'j1 = F11-V1-S1 =',mp.nstr(F11-V1+4*J(1,2),15))
S1=-4*J(1,2)
# f2a: photon 0 soft -> k0=0: D4=D5(=E). one-loop table in (l1, l4+l5)
Na=T('2a'); assert max(2*l[0]+l[3] for l,_ in Na)==4; hard=defaultdict(lambda:mp.mpf(0)); hard2=defaultdict(lambda:mp.mpf(0))
for l,c in Na:
    assert not any(l[6:]) and l[2]==0
    if 2*l[0]+l[3]==4: assert (l[0],l[3])==(1,2); hard[l[1],l[4]+l[5]]+=sg(l)*ev(c)
    if 2*l[1]+l[5]==4: assert (l[1],l[5])==(1,2); hard2[l[0],l[4]+l[3]]+=sg(l)*ev(c)
print('f2a: photon-1 face = mirror of photon-0 face:',all(abs(hard[k]-hard2[k])<1e-30 for k in set(hard)|set(hard2)),' inner labels',{k:mp.nstr(v,6) for k,v in hard.items() if v})
Ha=sum(v*J(*k) for k,v in hard.items()); HaU=None
# f2b: exact letters at this d with rational arithmetic
import subprocess
src=open('j2_letters.py').read()
# block integrals: B(n,m,q,p,kind)
def B(n,m,q,kind,p=1):
    t=p+2-D/2-n+q; return g(t)*(mp.beta(p+m+q+1-2*t,q+1) if kind=='F' else mp.beta(p+m+q+1,q+1-t))
# coefficients of C inner are polynomials in d: interpolate from integer d mod p with denominators cleared by (d-1)
import json
dat=json.load(open('j2_poly.json'))
def val(name):
    r=mp.mpf(0)
    for m,k,co in dat[name]: r+=sum(mp.mpf(a)/b*D**i for i,(a,b) in enumerate(co))*B(k[0],k[1],k[6],m)/2
    return r      # /2: outer label (1,2) at parent (1,3): E[D3]/Gamma(3); the factor E[D3]->J(1,2)*Gamma(3)/Gamma(2).. see norm below
Hb=val('C')*2; 
tot=2*Ha+Hb; print('C letters: (2 f2a + f2b without C0A, C1B)/8 =',mp.nstr(tot/8,15),'  -4 (F11 - V1#) =',mp.nstr(-4*(F11-V1),15)); need=(tot/8+4*(F11-V1))/2
print('   so each of C0A, C1B must integrate to',mp.nstr(need,15),'; vertex block: 4 V1# =',mp.nstr(4*V1,15),' ratio',mp.nstr(need/(4*V1),15))
ge=g(1+mp.mpf(E_.numerator)/E_.denominator); Bp=-J(1,2)+ge/(1-2*mp.mpf(E_.numerator)/E_.denominator)
dc=val('DC')*2/8; print('nested f2b: inner =',mp.nstr(dc,15),' wanted 16 J12 + 32 B\' =',mp.nstr(16*J(1,2)+32*Bp,15),'   product rule -16 J12 =',mp.nstr(-16*J(1,2),15))
print('int y^2 D = Gamma(1+eps)/(1-2eps) =',mp.nstr(Bp+J(1,2),15),' (d-independent part of the difference)/32 =',mp.nstr((dc+16*J(1,2))/32,15))
