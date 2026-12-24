"""The glued density A_d on (a0,a1,e3,e4,e5) in (0,oo)^5 and its explicit majorant G1. mpmath, complex d. (a0,e3)=(b,f), (a1,e4)=(a,e) for f2b and j1 x F."""
import pickle,mpmath as mp
from polys import Rd
from polys_b import table2b,table1,ry,defaultdict
R0=Rd(0)
_T=table2b(); _H=defaultdict(dict)
for k,c in _T.items(): _H[k[:2]][k[2:]]=c
_P={k:ry(t) for k,t in _H.items()}; _cD={k:t.get((0,1),R0) for k,t in _H.items()}; _D3=ry({(0,1):Rd(1)}); _I=ry(table1(['a0',3,'m',3,'a0'],(1,3)))
_G={k:Rd(v) for k,v in pickle.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'G2a.pkl'),'rb')).items()}
def cf(P): return [(e[0],mp.mpf(int(c.numerator))/int(c.denominator)) for e,c in P.terms()]
def tab(t): return {k:cf(c) for k,c in t.items()}
P_={k:tab(v) for k,v in _P.items()}; cD_=tab(_cD); D3_=tab(_D3); I_=tab(_I); G_=tab(_G)
class Dens:
    def __init__(s,d):
        s.d=d=mp.mpmathify(d); s.p=d/2; s.rho=mp.re(s.p); ev=lambda q:mp.fsum(c*d**n for n,c in q); s.N=8*(d-1)*(d-2)
        s.P={k:{m:ev(q) for m,q in v.items()} for k,v in P_.items()}; s.cD={k:ev(q) for k,q in cD_.items()}; s.D3={k:ev(q) for k,q in D3_.items()}; s.I={k:ev(q) for k,q in I_.items()}; s.G={k:ev(q) for k,q in G_.items()}
        s.Q={k:{m:s.P[k].get(m,0)-s.cD[k]*s.D3.get(m,0) for m in set(s.P[k])|set(s.D3)} for k in s.P}
        s.CA=4*(d-2)**3*(d-1)*(d+2)*(d+4)
    # ---- f2b
    def gb(s,a,b,f,e,forests=False):
        d,p=s.d,s.p; w=1/(a+e); x=e*w; dl=a*x; E=mp.exp(-e*x); Sh=mp.exp(-a)
        def Z(P,F): r=1/(b+F); y=F*r; return r**p*mp.exp(-F*y)*mp.fsum(c*r**k*y**l for (k,l),c in P.items())
        X=mp.fsum(w**n*x**m*Z(P,f+dl) for (n,m),P in s.P.items())*E
        fd=2*w+(d*d-4)/2*w*x; rh=x*(2-x)*(2+(d-2)*x)
        A=mp.fsum(w**n*x**m*Z(P,f) for (n,m),P in s.P.items() if n==1)*Sh+Z(s.I,f)*(rh*E+fd*(E-Sh))
        zd=Z(s.D3,f); D=mp.fsum(c*w**n*x**m for (n,m),c in s.cD.items())*zd*E; DA=mp.fsum(c*w**n*x**m for (n,m),c in s.cD.items() if n==1)*zd*Sh
        pf=e*f*f/2*w**p/s.N
        if forests: return [pf*z for z in (X,A,D,DA)]
        return pf*(X-A-D+DA)
    def jF(s,a,b,f,e):
        d,p=s.d,s.p; w=1/(a+e); x=e*w; r=1/(b+f); y=f*r; E=mp.exp(-e*x)
        return e*w**p*((4*x+(d-2)*x*x)*E+(d-2)**2/2*w*(E-mp.exp(-a)))*f*r**p*mp.exp(-f*y)*(4*y-2*(d-2)*y*y)
    def ga(s,a0,a1,e3,e4,e5,forests=False):
        d,p=s.d,s.p; S=a0+e3; tA=a1+e4+e5; sp=a1+e5; tB=a0+e3+e4; U=tA*S+e4*sp; y0=(e3*tA+e4*a1)/U; y1=(e5*tB+e4*a0)/U; E0=(e3+e4)*y0+(e4+e5)*y1
        v=(tA/U,-e4/U,tB/U,y0,y1); pw=[[mp.mpf(1)] for _ in v]
        for q,z in zip(pw,v):
            for _ in range(7): q.append(q[-1]*z)
        X=U**-p*mp.exp(-E0)*mp.fsum(c*pw[0][k[0]]*pw[1][k[1]]*pw[2][k[2]]*pw[3][k[3]]*pw[4][k[4]] for k,c in s.G.items())
        h=lambda y:y-(d-2)/2*y*y
        A=s.CA*(S*tA)**-p*tA**-3*h(e3/S)*mp.exp(-a1-e3*e3/S); B=s.CA*(sp*tB)**-p*tB**-3*h(e5/sp)*mp.exp(-a0-e5*e5/sp)
        pf=e3*e4*e5/s.N
        if forests: return [pf*z for z in (X,A,B)]
        return pf*(X-A-B)
    def glued(s,a0,a1,e3,e4,e5):
        ph=1/(1+e5)**2; return s.ga(a0,a1,e3,e4,e5)+ph*(s.gb(a1,a0,e3,e4)-s.jF(a1,a0,e3,e4))
    # ---- majorant
    def Mb(s,a,b,f,e):
        d,p,rho=s.d,s.p,s.rho; T=a+e; w=1/T; x=e*w; dl=a*x; S=b+f; E=mp.exp(-e*x); EE=2*T/(1+T)*(E+mp.exp(-a)); Dl=dl/(S+dl); c=lambda l:mp.mpf(1) if l<=1 else mp.mpf(l)**(mp.mpf(l)/2)*mp.exp(-mp.mpf(l-1)/2)
        ef=mp.exp(-f*f/(2*S)); s1=(1+S)**mp.mpf(-.5); ap=abs(p)
        def De(k,l):
            q=rho+k; return ef*Dl*S**-q*((ap+k)*c(l)*s1**l+(l*c(l-1)*s1**(l-1) if l else 0)+2*c(l+1)*s1**(l+1)*S/min(1,q-1))
        r=1/(S+dl); y=(f+dl)*r; zf=lambda P:S**-rho*mp.exp(-f*f/S)*mp.fsum(abs(z)*S**-k*(f/S)**l for (k,l),z in P.items()); t=0
        for (n,m),P in s.P.items():
            if n==0: t+=x**m*E*(abs(s.cD[n,m])*mp.fsum(abs(z)*De(k,l) for (k,l),z in s.D3.items())+r**rho*mp.exp(-(f+dl)*y)*mp.fsum(abs(z)*r**k*y**l for (k,l),z in s.Q[n,m].items()))
            else: t+=w*x**m*(E*mp.fsum(abs(z)*De(k,l) for (k,l),z in P.items())+EE*zf(s.Q[n,m]))
        t+=zf(s.I)*((4*x+abs(2*d-6)*x*x+abs(d-2)*x**3)*E+w*(2+abs(d*d-4)/2*x)*EE)
        return e*f*f/2*T**-rho/abs(s.N)*t
    def MjF(s,a,b,f,e):
        d,rho=s.d,s.rho; T=a+e; w=1/T; x=e*w; S=b+f; y=f/S; E=mp.exp(-e*x); EE=2*T/(1+T)*(E+mp.exp(-a)); q=abs(d-2)
        return e*T**-rho*((4*x+q*x*x)*E+q*q/2*w*EE)*f*S**-rho*mp.exp(-f*y)*(4*y+2*q*y*y)
    def Ma(s,a0,a1,e3,e4,e5):
        d,p,rho=s.d,s.p,s.rho; S=a0+e3; tA=a1+e4+e5; sp=a1+e5; tB=a0+e3+e4; U=tA*S+e4*sp; y0=(e3*tA+e4*a1)/U; y1=(e5*tB+e4*a0)/U; E0=mp.exp(-(e3+e4)*y0-(e4+e5)*y1)
        v=(tA/U,e4/U,tB/U,y0,y1); pw=[[mp.mpf(1)] for _ in v]
        for q,z in zip(pw,v):
            for _ in range(7): q.append(q[-1]*z)
        t=U**-rho*E0*mp.fsum(abs(c)*pw[0][k[0]]*pw[1][k[1]]*pw[2][k[2]]*pw[3][k[3]]*pw[4][k[4]] for k,c in s.G.items() if k[2]<3 and k[0]<3)
        q=abs(d-2); h=lambda y:y+q/2*y*y
        def face(S,tA,sp,tB,e3,y0,W0,a1,g):
            U0=(S*tA)**-rho; r=tB/U; TT=2*tA/(1+tA)
            return abs(s.CA)*(E0*U0*(abs(p)*e4*sp/U*r**3*h(y0)+3*r*r*e4*e4/(U*tA)*h(y0)+tA**-3*(1+q)*e4*W0/(U*S))+U0*tA**-3*h(e3/S)*mp.exp(-e3*e3/S)*TT*(mp.exp(-g*g/(2*tA))+mp.exp(-a1)))
        W0=a0*a1+e3*e5
        t+=face(S,tA,sp,tB,e3,y0,W0,a1,e4+e5)+face(sp,tB,S,tA,e5,y1,W0,a0,e3+e4)
        return e3*e4*e5/abs(s.N)*t
    def maj(s,a0,a1,e3,e4,e5):
        ph=1/(1+e5)**2; return s.Ma(a0,a1,e3,e4,e5)+ph*(s.Mb(a1,a0,e3,e4)+s.MjF(a1,a0,e3,e4))
