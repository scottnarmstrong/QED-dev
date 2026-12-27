"""The systems of the panels as integer polynomials; writes integer_systems.pkl."""
import sys
from gauged_system import *
import math
B0,S0,A0=pickle.load(open('origin.pkl','rb')); A,A1=pickle.load(open('gauged.pkl','rb')); CO=FF+CF
def integer(Am,rows):
    M={k:c for k,c in Am.items() if k[0] in rows}; D=lcmden(M); den=1; P_={k:sp.Poly(sp.expand(sp.cancel(c*D)),x) for k,c in M.items()}; PD=sp.Poly(sp.expand(D),x)
    for q_ in [PD]+list(P_.values()):
        for c in q_.all_coeffs(): den=math.lcm(den,int(sp.Rational(c).q))
    Z=lambda q_:[int(c*den) for c in reversed(q_.all_coeffs())]
    N={k:Z(q_) for k,q_ in P_.items()}; D=Z(PD); g=0
    for f in [D]+list(N.values()):
        for c in f: g=math.gcd(g,c)
    s=1 if sum(c*0.4**i for i,c in enumerate(D))>0 else -1
    return [s*c//g for c in D],{k:[s*c//g for c in f] for k,f in N.items()}
G0=integer(A0,Fn); GV=integer(A0,['V','W']); G1=integer(A1,FF)
Lam=1
for v in S0.values():
    for i,c in enumerate(reversed(sp.Poly(v,x).all_coeffs())):
        d=int(sp.Rational(c).q)
        while d%2==0: d//=2
        Lam=math.lcm(Lam,d)
print('Lam',Lam,sp.factorint(Lam)); 
for nme,(D,N) in (('first',G0),('V,W first',GV),('regular',G1)): print(nme,'D',D,'nonzeros',len(N),'max degree',max(len(f) for f in N.values())-1,'max coefficient',max(abs(c) for f in N.values() for c in f))
pickle.dump((G0,GV,G1,Lam),open('integer_systems.pkl','wb'))
