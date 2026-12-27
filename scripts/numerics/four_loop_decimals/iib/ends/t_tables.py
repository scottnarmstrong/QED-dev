"""The integer data of one end in t.  usage: t_tables.py AT TL SC DEL   Writes data16_AT.pkl."""
import sys,pickle,math,random
from math import lcm,log2
from fractions import Fraction as F
import numpy as np
from flint import fmpq,fmpq_poly,fmpz_poly
C_='';at,tL,SC=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]);sys.path.insert(0,'../start_panels')
from system import shape
z=pickle.load(open(C_+'end16_%d.pkl'%at,'rb'));n=16;SI,UI=z['SI'],z['UI'];ev=z['ev'];p,r=z['p'],z['r'];sg,tu=z['sig'],z['tau'];kap=z['dl']
bl=lambda x:abs(x).bit_length();tb=lambda c:(1+max(bl(x) for x in c)) if any(c) else 0;bd=lambda N,t:N<<(t-1) if t else 0
S=SI;U=[[UI[i][j] for i in range(n)] for j in range(n)];D=z['D'];N=[[z['NI'].get((i,j),[]) for i in range(n)] for j in range(n)]
tau=[a*b for a,b in zip(sg,tu)];h=-2*min(ev);f=[2*e+h for e in ev];res=[[(0,0,0)]*n for _ in range(n)]
for i in range(n):
    c=(p+ev[i])*kap[i];res[i][i]=(0,max(c,0),max(-c,0))
for (i,l),c in z['LI'].items():res[i][l]=(ev[i]-ev[l],max(c,0),max(-c,0))
k,g=z['k1'],z['k2']-p;e1=[[x+1 if x else 0 for x in q] for q in z['e1']];eG=[[x+1 if x else 0 for x in q] for q in z['e2']];nW,nG=z['l1']-k,z['l2']-p-g
nU=max(len(c) for u in U for c in u);eU=[[tb(U[j][i]) for j in range(n)] for i in range(n)];nD=len(D)-1;eD=tb(D[1:]);d=D[0];assert bd(nD,eD)+1<=d
# ---- weights of the forms: b PW_m(s + b y)  or  T y^-2 PW_m(T/y),  s = 4/3
X=fmpq_poly([0,1]);s=fmpq(4,3);one=fmpq_poly([1]);PW=[(one,one),(X,one),(X**2,one),(X**3,one),(one,X),(one,X**2),(one,X**3),(one,X+4),(one,(X+4)**2),(one,X+4+s),(one,X-s),(one,(X-s)**2)]
def flat(D):
    """D times a polynomial E close to D(0)/D with few bits, of the lowest degree such that deg * 2^(bits) of the tail is below D(0)/4"""
    for e in range(0,16):
        c=[fmpq(1)]
        for i in range(1,e+1):c.append(-sum((D[j]*c[i-j] for j in range(1,min(i,D.degree())+1)),fmpq(0))/D[0])
        E=fmpq_poly([fmpq(round(float(int(x.p)/int(x.q))*256),256) for x in c]);G=D*E;m=max([abs(float(int(G[i].p)/int(G[i].q))) for i in range(1,G.degree()+1)]+[0])/abs(float(int(G[0].p)/int(G[0].q)))
        if 2*G.degree()*m<.25:return G,E
    raise SystemExit('flat')
W=[]
for a,c in PW:
    if at:a,c=a(s+X/3)*fmpq(1,3),c(s+X/3)
    else:
        m=max(a.degree(),c.degree());rev=lambda q:sum((q[i]*fmpq(32)**i*X**(m-i) for i in range(q.degree()+1)),fmpq_poly([]));a,c=rev(a)*32,rev(c)*X**2
    q=a.gcd(c);W.append((a//q,c//q))
val=lambda q:next(i for i in range(q.degree()+1) if q[i]!=0);used=sorted({m for _,m in shape});rho=max(val(W[m][1]) for m in used);den=one
for m in used:c=W[m][1];c=fmpq_poly(c.coeffs()[val(c):]);den=den*(c//den.gcd(c))
den,FE=flat(den);nmr={m:(W[m][0]*den*X**rho)//W[m][1] for m in used};L=1
for q in [den]+list(nmr.values()):
    for c in q.coeffs():L=lcm(L,int(c.q))
gg=0
for c in den.coeffs():gg=math.gcd(gg,int((c*L).p))
for q in nmr.values():
    for c in q.coeffs():gg=math.gcd(gg,int((c*L).p))
ti=lambda q:[int((c*L).p)//gg for c in q.coeffs()];DR=ti(den);RN={m:ti(nmr[m]) for m in used}
if DR[0]<0:DR=[-x for x in DR];RN={m:[-x for x in q] for m,q in RN.items()}
T=z["N"]+(22 if at else 34);g1=max(k-r-p,rho+(-min(ev))+2);sc=1;ser={}
for m in used:                                                            # exact series below the order g1
    a=[F(x) for x in RN[m]]+[F(0)]*T;o=[]
    for i in range(T):
        v=(a[i]-sum(DR[j]*o[i-j] for j in range(1,min(i,len(DR)-1)+1)))/DR[0] if i<g1 else None
        if v is None:break
        o.append(v);sc=lcm(sc,v.denominator)
exact=sc.bit_length();sc<<=max(0,SC-exact)
for m in used:
    a=[x*sc for x in RN[m]]+[0]*T;o=[]
    for i in range(T):v=(2*a[i]+DR[0])//(2*DR[0]);o.append(v);[a.__setitem__(i+j,a[i+j]-v*DR[j]) for j in range(1,len(DR)) if i+j<len(a)]
    while o and o[-1]==0:o.pop()
    ser[m]=o
co=[c for c,_ in shape];wm=[m for _,m in shape];Rm={m:[x*sc for x in RN[m]] for m in used};DP=fmpz_poly(DR)
Q={};E={}
for c,m in set(shape):
    for j in range(n):
        q=fmpz_poly((fmpz_poly(UI[c][j])*fmpz_poly(ser[m])).coeffs()[:T]);Q[c,m,j]=[int(x) for x in q.coeffs()];E[c,m,j]=[int(x) for x in (fmpz_poly(Rm[m])*fmpz_poly(UI[c][j])-DP*q).coeffs()]
low=lambda c:next(i for i,x in enumerate(c) if x);gq=min(low(c) for c in E.values() if any(c));assert gq>=g1,(gq,g1);g1=gq
nE=max(map(len,E.values()))-g1;eE=[[tb(E[c,m,j]) for j in range(n)] for c,m in shape];eQ=[[tb(Q[c,m,j]) for j in range(n)] for c,m in shape]
pole=max(2*(rho-low(c)-ev[j]) for (_,_,j),c in Q.items() if any(c));nDR=len(DR)-1;eDR=tb(DR[1:]);dR=DR[0];assert bd(nDR,eDR)+1<=dR
# ---- weights
fl=lambda a,b:float(F(a,b));Lm=np.zeros((n,n));th=2/2**tL
for (i,l),c in z['LI'].items():Lm[i,l]=abs(fl(c*sg[l],kap[i]*sg[i]))
W1=np.array([[fl(bd(nW,e1[i][j]),kap[i]*sg[i]) for j in range(n)] for i in range(n)]);U1=np.array([[fl(bd(nU,eU[i][j]),tu[j]) for j in range(n)] for i in range(n)]);A=W1@U1/float(d-bd(nD,eD))
q1=[np.array([fl(bd(T,eQ[a][j]),sc*tu[j]) for j in range(n)]) for a in range(40)]
from mpmath import mp,mpf;mp.dps=250;so=pickle.load(open('../start_panels/sol.pkl','rb'));Zv=[mpf(x)/mpf(2)**so['WP'] for x in (so['Y'] if at else so['y0'])[:16]]
gm=[sum(mpf(sum(SI[i][j]))*Zv[j] for j in range(n))/sg[i] for i in range(n)];gam=np.array([abs(float(x)) if abs(x)>mpf(2)**-150 else 0. for x in gm])
Li=sum(np.linalg.matrix_power(1.02*2**tL*Lm,q) for q in range(8));assert not np.linalg.matrix_power(Lm,8).any()
targ=q1+[U1[i]/8 for i in range(16)] if at else [U1[i] for i in range(16)]+[q*2.**-60 for q in q1]
DEL=int(sys.argv[4]);import json;W6=json.load(open('../start_panels/weights8.json'))['w'][6]
DZ=[W6[j]*199773428464684159937307/2.**432 if at else 2.**-DEL for j in range(n)]                       # bound of Start.Chain.regular with eps = 2^12
Sd=np.array([sum(abs(fl(sum(SI[i][j]),sg[i]))*DZ[j]*2.**300 for j in range(n)) for i in range(n)])      # |S(1)| times the start error, scaled by 2^300
def obj(lg):
    w=Li@np.exp(lg);om=(A@w/w).max()*2.**300;V=max(q@w for q in targ)
    return np.log(V*(12*om*(gam/w).max()/(k-r-p-(max(f)-min(f))/2-2*th)+(3*(Sd/w).max() if at else 0)))
random.seed(2);lg=np.log(gam+1e-6*gam.max()) if not at else np.log(Sd/Sd.max()+1e-9);o=obj(lg);st=4.
while st>.05:
    im=False
    for i in random.sample(range(n),n):
        for s_ in (st,-st):
            l2=lg.copy();l2[i]+=s_;o2=obj(l2)
            if o2<o-1e-9:lg,o,im=l2,o2,True
    if not im:st/=2
w=Li@np.exp(lg);sh=max(0,int(max(log2(tu[i])-log2(w[i]) for i in range(n)))+12)
wt=[max(1,int(F(float(w[i]))*2**sh/tu[i])) for i in range(n)];wn=[a*b for a,b in zip(tau,wt)];vn=[sum(bd(nU,eU[i][j])*wt[j] for j in range(n)) for i in range(n)]
big=lambda P:min((rr//l).bit_length()-1 if l else 10**6 for l,rr in P)
assert all((sum((res[i][j][1]+res[i][j][2])*wn[j] for j in range(n) if j!=i)<<tL)<=kap[i]*wn[i] for i in range(n)),'tL'
assert all(sum(res[i][j][1]!=res[i][j][2] and f[i]!=f[j]+2*res[i][j][0] for j in range(n) if j!=i)==0 for i in range(n)) and all(2*res[i][i][1]+kap[i]*h==2*res[i][i][2]+kap[i]*(2*p+f[i]) for i in range(n))
tW=big([(sum(bd(nW,e1[i][j])*vn[j] for j in range(n)),kap[i]*wn[i]*d) for i in range(n)]);tG=big([(sum(bd(nG,eG[i][j])*wt[j] for j in range(n)),wn[i]) for i in range(n)])
qs=[sum(bd(T,eQ[a][j])*wt[j] for j in range(n)) for a in range(40)];tQ=[(x//sc+1).bit_length() for x in qs];es=[sum(bd(nE,eE[a][j])*wt[j] for j in range(n)) for a in range(40)];tE=[big([(x,sc*(dR-bd(nDR,eDR)))]) for x in es]
M=1
for x in kap:M=lcm(M,x)
Lz=[[(res[i][j][1]-res[i][j][2])*(M//kap[i]) if i!=j else 0 for j in range(n)] for i in range(n)];sq=0;Y=Lz
while any(any(x) for x in Y):Y=[[sum(Y[i][l]*Y[l][j] for l in range(n)) for j in range(n)] for i in range(n)];sq+=1
bi=lambda cs:1+max(bl(x) for c in cs for x in (c or [0]));a=bi(c for q in S for c in q);b=max(bi(c for q in N for c in q),bi([D]));u=bi(c for q in U for c in q);aR=max(bi(Rm.values()),bi([DR]));bE=bi(ser.values())
m_=lambda c,wd:len(c)<<wd                                                 # the bound `m` of ofCode
bR=max(bi(Q.values()),max((m_(UI[c][j],u)*m_(ser[m],bE)).bit_length()+1 for c,m in set(shape) for j in range(n)))
m1=max(m_(D,b)*(kap[i]*len(S[i][j])*m_(S[i][j],a)+sum((res[i][l][1]+res[i][l][2])*m_(S[l][j],a) for l in range(n)))+kap[i]*sum(m_(S[i][l],a)*m_(N[j][l],b) for l in range(n)) for i in range(n) for j in range(n))
m2=max(sum(m_(S[i][l],a)*m_(U[j][l],u) for l in range(n))+tau[j] for i in range(n) for j in range(n));m4=max(m_(Rm[m],aR)*m_(UI[c][j],u)+m_(DR,aR)*(T<<bR) for c,m in set(shape) for j in range(n))
wd=max(bl(x) for x in (m1,m2,m4))+1;wd=max(wd,max(max(map(max,t)) for t in (e1,eG,eU,eE,eQ))+2)
# ---- constants
lg2=lambda x:float(mp.log(abs(x),2)) if x else -9999.
mu=k-r-p-(max(f)-min(f))/2-2*th;gb=max(abs(gm[i])*sg[i]/wn[i] for i in range(n));H=4*mpf(2)**-tW/(1-mpf(2)**-tG)*d/(d-bd(nD,eD));kp=3*H*gb/mu;nu=g1-(rho-min(ev)+2*th);qe=pole/2+2*th
def one_(q,e):
    ro=mpf(2)**q;ep=mpf(2)**-min(e,2000);Mc=2*ro;Nc=2*(ep+(ro+ep)*mpf(2)**-tG/(1-mpf(2)**-tG));return (Mc+Nc)*kp/(mu-qe+1)+Nc*(gb+kp)/(nu+1)
err=max(one_(q,e) for q,e in zip(tQ,tE))
print('AT',at,'conditions: mu %.2f > 0 | pole/2+2th=%.2f < mu+1 %s | nu=%.2f > -1 %s | 2rho+h<=2g1+lo+pole %s'%(mu,pole/2+2*th,pole/2+2*th<mu+1,nu,nu>-1,2*rho+h<=2*g1+min(f)+pole))
print('Data: n %d w %d a %d b %d u %d p %d r %d k %d g %d h %d nW %d nG %d nU %d tW %d tG %d tL %d nD %d eD %d d %d kap %d bits sq %d M %d bits, wt up to %d bits'%(n,wd,a,b,u,p,r,k,g,h,nW,nG,nU,tW,tG,tL,nD,eD,d,max(map(bl,kap)),sq,bl(M),max(map(bl,wt))))
print('RowData: rho %d pole %d K 1 C 1 T %d g %d a %d b %d (series %d) d %d nD %d eD %d nE %d tQ %s tE %s sig %d bits (%d for exactness), weights used %s'%(rho,pole,T,g1,aR,bR,bE,dR,nDR,eDR,nE,'%d..%d'%(min(tQ),max(tQ)),'%d..%d'%(min(tE),max(tE)),bl(sc),exact,used))
print('error of the vector gamma relative to the weights 2^%.1f, largest |gamma_i|/w_i 2^%.1f; size of gamma'%(lg2(kp),lg2(gb)),['%.1f'%lg2(x) for x in gm])
print('ERROR of the 40 integrals (bound of Data.value without the start error): 2^%.1f'%lg2(err));V=[lg2(kp*vn[i]*(1+mpf(2)**-tG)) for i in range(16)];print('ERROR of the functions at the end from the bound of gamma, function 0..15: 2^',['%.0f'%v for v in V],flush=True)
pickle.dump(dict(at=at,n=n,w=wd,a=a,b=b,u=u,p=p,r=r,k=k,g=g,S=S,N=N,U=U,D=D,kap=kap,res=res,f=f,h=h,tau=tau,wt=wt,nW=nW,eW=e1,nG=nG,eG=eG,nU=nU,eU=eU,tW=tW,tG=tG,tL=tL,d=d,nD=nD,eD=eD,M=M,sq=sq,vn=vn,
 row=dict(rho=rho,pole=pole,K=1,C=1,T=T,g=g1,a=aR,b=bR,num=RN,ser=ser,bE=bE,shape=shape,D=DR,d=dR,nD=nDR,eD=eDR,sig=sc,eQ=eQ,nE=nE,eE=eE,tQ=tQ,tE=tE)),open(C_+'data16_%d.pkl'%at,'wb'))
