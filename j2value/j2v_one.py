"""one-loop: F2_1 = 2, j1 = F11 - V1 - S1 = 9/2 from the kind-p/t tables, same scale integration + trapezoid"""
import sys; from j2v_gen import *; from objs import numer,tokens,geo; import math
V,m2=geo('1'); ev=lambda c:sum(z*4**i for i,z in enumerate(c)); X=lambda k:{(l[0],l[3]):ev(c) for l,c in numer(k,tokens('1'),V,m2) if ev(c)}
def table(T,nu3):
    g=defaultdict(Fr)
    for (i,j),c in T.items():
        for k,v in outer4(1-i,nu3-j).items(): g[k]+=Fr(c)*(-1)**((i+j)%2)*v
    return {k:v for k,v in g.items() if v}
def integ(terms,nu3,h):
    s=0
    for n in range(-int(60/h),int(60/h)+1):
        x=n*h; a0,a3=(math.exp(x),1.) if x<0 else (1.,math.exp(-x)); r=1/(a0+a3); y=a3*r; zero=0
        for g,E in terms:
            e=dict(F=a3*y,S=a0)[E]
            for (k,yy),c in g.items():
                q=2-k; z=float(c)*r**(2+k)*y**yy*a0*a3**nu3; assert q>=0      # dims 1+nu3-2-k
                q=1+nu3-2-k; 
                if q==0: s-=z*math.log(e); zero+=z
                else: s+=z*math.gamma(q)*e**-q
        assert abs(zero)<1e-10
    return s*h
P_=table(X('p'),max(j for _,j in X('p'))); n3p=max(j for _,j in X('p')); t=X('t'); n3=max(j for _,j in t); g=table(t,n3); crit={k:-v for k,v in g.items() if 1+n3-2-k[0]==0}
soft={k:v for k,v in table({(1,2):32},n3).items()}; soft={k:-v for k,v in soft.items()}
for h in (0.5,0.3): print('h',h,'F2_1 =',integ([(P_,'F')],n3p,h)/48,' j1 =',integ([(g,'F'),(crit,'S'),(soft,'F')],n3,h)/8)
