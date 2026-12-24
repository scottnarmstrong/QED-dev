"""Two-loop residual a2 - J2(f2a) - J2(f2b) from faces + counterterms, exact definitions. DR: twoloop.py dr 1e-5 ; model: twoloop.py md lam Lam"""
import sys
from fractions import Fraction as Q
import mpmath as mp
mp.mp.dps=50
MODE_=sys.argv[1]; _a=sys.argv[2:]
from objs import *
import rb2; from rb2 import *
import ser,inspect
if MODE_=='dr': EPS=Q(_a[0]); d=4-2*EPS
else: d=Q(4); LAM,LL=mp.mpf(_a[0]),mp.mpf(_a[1])
rb2.DIM=d; _g=dict(ser.__dict__,DD=d); _src=inspect.getsource(ser.outer).replace('(4+2*(n-1))','(DD+2*(n-1))').replace("{k:int(v.numerator)*iv(int(v.denominator))%P for k,v in r.items() if v}","{k:v for k,v in r.items() if v}"); exec(_src,_g); outer=_g['outer']; ser._o.clear()
F=lambda q:mp.mpf(q.numerator)/q.denominator if isinstance(q,Q) else mp.mpf(q)
D_=F(d); evd=lambda c:sum(z*d**i for i,z in enumerate(c))
_m={}
def B(n,m,q,p,kind):
    """int da dae ae^p w^n x^m delta^q V^(-d/2) * (exp(-Vx^2) | exp(-a)) * regulator"""
    key=(n,m,q,p,kind)
    if key in _m: return _m[key]
    t=p+2-D_/2-n+q      # int V^(t-1) e^{-V E} = Gamma(t) E^-t
    if MODE_=='dr':
        r=mp.gamma(t)*(mp.beta(p+m+q+1-2*t,q+1) if kind=='F' else mp.beta(p+m+q+1,q+1-t))
    else:
        l2,L2=LAM**2,LL**2; T=int(mp.nint(t)); e0=(lambda x:x*x) if kind=='F' else (lambda x:1-x)
        def g(x):
            E1=e0(x)+l2*(1-x); E2=e0(x)+L2*(1-x); pre=x**(p+m+q)*(1-x)**q
            return (pre*(mp.log(E2/E1) if T==0 else mp.gamma(T)*(E1**-T-E2**-T) if T>0 else (E1*mp.log(E1)-E2*mp.log(E2)) if T==-1 else mp.nan)) if E1>0 else mp.mpf(0)
        r=mp.quad(g,sorted({mp.mpf(0),mp.mpf(1),l2,LAM,5*LAM,mp.mpf('.03'),mp.mpf('.3'),mp.mpf('.8'),1-1/LL,1-1/L2,1-mp.mpf('.01')}))
    _m[key]=r; return r
def table(x_,kind,toks,nu,V,m2,twol):
    """(w1,x1,i,j)-polynomial (block 1,4 integrated) or one-loop (i,j) table"""
    N=numer(kind,toks,V,m2); r={}
    if not twol:
        for l,c in N: r[(nu[0]-l[0],nu[3]-l[3])]=r.get((nu[0]-l[0],nu[3]-l[3]),0)+evd(c)*(-1)**(sum(l)%2)
        return r
    T=[(tuple(0 if i==2 else nu[i]-l[i] for i in range(9)),evd(c)*(-1)**(sum(l)%2)) for l,c in N]; V=[[-z for z in v] if v[3]==-1 else v for v in V]
    memo.clear(); VV=[[v[0],v[1],0,-v[3]] for v in V]; used={i for t,_ in T for i in range(9) if t[i]}; assert all(V[i][2]==0 for i in used)
    return {k:v for k,v in inner([v if i in used else [0,0,0,0] for i,v in enumerate(VV)],m2,T,10**60).items()}
def out(ij,nu3):     # outer integral of D0^i D3^j lifted to parent (1,nu3), on shell, regulated
    return sum(F(Q(v))*B(n,m,0,nu3-1,'F') for (n,m),v in outer(*ij).items())/mp.factorial(nu3-1)
V1,m1_=geo('1'); V2,m2_=geo('2b')
n1p,n1t=nuof_=[0]*2; nu=lambda N:[max(0,max(l[i] for l,_ in N)) for i in range(9)]
tk1=tokens('1'); ins1=['a0',3,'m',3,'a0']
def one(kind,t):
    n=nu(numer(kind,t,V1,m1_)); return sum(F(v)*out(k,n[3]) for k,v in table('1',kind,t,n,V1,m1_,False).items())
nP=1/(8*(D_-1)*(D_-2)); F21=one('p',tk1)*nP; F21m=-one('p',ins1)*nP; F11=one('t',tk1)/8; m1=one('S',tk1)/4
OS=lambda p=1:sum(c*B(*k,0,1,'F') for k,c in osd.items())
fc=(D_*D_-4)/4
osd={(1,0):2,(1,1):2*fc,(0,1):4,(0,2):2*(D_-2)-2,(0,3):-(D_-2)}      # f_d w + rho_d
print('m1 / OS density integral =',mp.nstr(m1/OS(),20))
# f2b faces
def f2b(kind,norm):
    tk=tokens('2b'); N=numer(kind,tk,V2,m2_); n=nu(N); c=table('2b',kind,tk,n,V2,m2_,True); g=(1,4); n3=n[3]
    insT,grT=contract(tk,g); assert not any(k[2] or k[3] for k in c); W=lambda k:2*k[4]+k[5]
    I=table('',kind,insT,[1,0,0,n3]+[0]*5,V1,m1_,False); G=table('',kind,grT,[1,0,0,n3]+[0]*5,V1,m1_,False)
    lead={k:v for k,v in c.items() if k[0]==1}; assert max(k[0] for k in c)==1
    sel=lambda ij,k:v if (v:=0) else 0
    # soft D: lowest C weight
    j0=min(W(k) for k in c); soft=lambda X:{k:v for k,v in X.items() if (2*k[0]+k[1] if len(k)==2 else W(k))==j0}
    def blk(X,kind_):   # block integral with outer replaced by value function
        return lambda val:sum(F(v)*B(k[0],k[1],0,1,kind_)*val(k[4:]) for k,v in X.items())
    vo=lambda ij:out(ij,n3); J12=None
    r={}
    for nm,cc,II,GG,val in (('A',lead,I,G,vo),('DA',soft(lead),soft(I),soft(G),vo)):
        # note: soft terms are plain labels D3^j0 -> label (1,2) of the same parent, so the same outer functional applies (undamped)
        sh=blk(cc,'S')(val); fw=2*B(1,0,0,1,'S')+2*fc*B(1,1,0,1,'S'); insv=sum(F(v)*val(k) for k,v in II.items()); grv=sum(F(v)*val(k) for k,v in GG.items())
        q=lambda X,s:X   # mass coefficient M with shape s
        def Mrow(s): 
            tot=0
            for ij in {k[4:] for k in cc}:
                a0,a1=cc.get((1,0,0,0)+ij,0),cc.get((1,1,0,0)+ij,0); a0,a1=F(Q(a0)),F(Q(a1)); tot+=(a0+s*a1)/(1+s*fc)*val(ij)
            return tot
        r[nm]=dict(true=sh+insv*(OS()-fw),sharp=sh,rowM_g=sh+Mrow(4/(D_+2))/2*(OS()-fw),rowM_k=sh+Mrow(mp.mpf(2)/3)/2*(OS()-fw),study0=blk(cc,'F')(val),half=sh+(insv+(mp.mpf(1)/2-(D_-2)**2/(2*(D_-1)))/2*grv)*(OS()-fw),study=blk(cc,'F')(val)+Mrow(mp.mpf(2)/3)/2*(OS()-2*B(1,0,0,1,'F')-2*fc*B(1,1,0,1,'F')),
              check=(Mrow(4/(D_+2))+(D_-2)**2/(2*(D_-1))*grv)/(2*insv) if insv else mp.mpf(0), true_undamped=None)
    r['D']=blk(soft(c),'F')(vo); r['keys']={k[4:] for k in soft(c)}; r['n3']=n3
    r={k:({a:(b*norm if a!='check' and b is not None else b) for a,b in v.items()} if isinstance(v,dict) else v*norm if k=='D' else v) for k,v in r.items()}
    return r
P2=f2b('p',nP); print('soft D outer keys',P2['keys'],'parent of line 3:',P2['n3'],' (M+c graph)/(2 insertion): A',mp.nstr(P2['A']['check'],18),'DA',mp.nstr(P2['DA']['check'],18))
Vs=2*(D_-2)/D_*(mp.gamma(2-D_/2) if MODE_=='dr' else mp.log((1+LL**2)/(1+LAM**2)))
S1=-4*sum(1 for _ in [0])*(B(0,0,0,1,'F'))
print('D face / (S1 F2_1) =',mp.nstr(P2['D']/(S1*F21),18))
CT=m1*F21m-F11*F21; fa=2*Vs*F21
nrm=mp.gamma(3-D_/2)**2 if MODE_=='dr' else 1
for k in ('true','half','sharp','rowM_g','rowM_k'):
    print(MODE_,_a,k.ljust(8),'residual =',mp.nstr((CT+fa+P2['A'][k]+P2['D']-P2['DA'][k])/nrm,18))
print('f2b part only with study damping:',mp.nstr((CT+P2['A']['study']+P2['D']-P2['DA']['study'])/nrm,15))

Cv=2*(D_-2)/D_/mp.beta(4,D_/2-1)      # f2a vertex block: constant critical coefficient, both electron lines doubled -> density x^3 (vstudy.py)
Vst=Cv/D_*mp.gamma(2-D_/2) if MODE_=='dr' else Cv*mp.quad(lambda x:x**3*mp.log((x*x+LL**2*(1-x))/(x*x+LAM**2*(1-x))),[0,LAM,mp.mpf('.5'),1-1/LL,1-1/LL**2,1])
print('study damping + rho row (NOT the object of the draft): residual =',mp.nstr((CT+2*Vst*F21+P2['A']['study']+P2['D']-P2['DA']['study'])/nrm,15),' -127/3 =',mp.nstr(-mp.mpf(127)/3,15))

print('study damping, critical coefficient only (two_k.py, draft): residual =',mp.nstr((CT+2*Vst*F21+P2['A']['study0']+P2['D']-P2['DA']['study0'])/nrm,15))
