"""Truncated series at one end with all residuals and constants of the error bound.  usage: end_data.py AT LB N N0 K0 TS TU   (environment CLASS, SAVE)"""
import sys,pickle,time,os
at,lb,N,N0,K0,TS,TU=map(int,sys.argv[1:8]);t0=time.time()
sys.argv=['x',str(at),str(N)];s0=open('end_lattice.py').read();exec(s0[:s0.index("tr=lambda f")])
from fractions import Fraction as Fr
from math import lcm
import numpy as np
from flint import fmpz_poly
fq=lambda z:fmpq(Fr(z).numerator,Fr(z).denominator);fr=lambda z:Fr(int(z.p),int(z.q))
d=pickle.load(open('S_exact_%d.pkl'%at,'rb'));NS=len(d['Sk']);p=d['S'];nm=pickle.load(open('normal_%d.pkl'%at,'rb'));ev=[Fr(z) for z in nm['ev']]
cache='exact_%d.pkl'%at
Cm=[[Fr(z) for z in r] for r in nm['C']];L=[[Fr(z) for z in r] for r in nm['L']]
if os.path.exists(cache):S0,U0=[[[fmpq_poly(f) for f in r] for r in M_] for M_ in pickle.load(open(cache,'rb'))]
else:
    Sk=[fmpq_mat(n,n,[fq(z) for z in m]) for m in d['Sk']];src=open('end_series.py').read();a=src.index("def inv_series");b_=src.index("p,Uk=inv_series(Sk)");NM=NS;O=fmpq_mat(n,n);exec(src[a:b_].replace("range(10)]","range(NM)]"));pp,Uk=inv_series(Sk)
    assert pp+p>=0;Uk=([O]*(pp+p)+Uk)[:NS];Ci=fmpq_mat(n,n,[fq(z) for r in Cm for z in r]).inv()
    po=lambda Mk:[[fmpq_poly([m[i,j] for m in Mk]) for j in range(n)] for i in range(n)];So,Uo=po(Sk),po(Uk);tr=lambda f:mk(f,0,NS)
    sh=lambda i,j:fmpq_poly([0]*int(ev[i]-ev[j])+[1])
    S0=[[tr(sum((sh(i,l)*fq(Cm[i][l])*So[l][j] for l in range(n) if Cm[i][l]),fmpq_poly([]))) for j in range(n)] for i in range(n)]
    U0=[[tr(sum((Uo[i][l]*sh(l,j)*Ci[l,j] for l in range(n) if Ci[l,j]!=0),fmpq_poly([]))) for j in range(n)] for i in range(n)]
    pickle.dump([[[[z for z in f.coeffs()] if False else [fmpq(z) for z in f.coeffs()] for f in r] for r in M_] for M_ in (S0,U0)],open(cache,'wb')) if False else None
    print('exact S, U in the new rows',round(time.time()-t0),'s',flush=True)
# scaled : coefficient k times b^k ; U also b^-p
b=fmpq(1,2**lb);sc=lambda f,m,q:[f[k]*b**(k-q) if k<=f.degree() else fmpq(0) for k in range(m)] if f!=0 else []
Sy=[[sc(S0[i][j],N,0) for j in range(n)] for i in range(n)];Uy=[[sc(U0[i][j],N,p) for j in range(n)] for i in range(n)]
rnd=lambda z,D:(2*int(z.p)*D+int(z.q))//(2*int(z.q))
def dens(get,K,T):
    o=[]
    for a in range(n):
        m=1
        for f in get(a):
            for z in f[:K]:m=lcm(m,int(z.q))
        o.append(m)
    raw=[x.bit_length() for x in o];return [x<<max(0,T-x.bit_length()) for x in o],raw
sig,rs=dens(lambda i:Sy[i],N0,0)
if os.environ.get('CLASS'):                                  # one common factor for all rows with exponents in the same class mod 1
    for cl in {e%1 for e in ev}:
        m=1
        for i in range(n):
            if ev[i]%1==cl:m=lcm(m,sig[i])
        for i in range(n):
            if ev[i]%1==cl:sig[i]=m
    print('class factors',sorted({x.bit_length() for x in sig}))
sig=[x<<max(0,TS-x.bit_length()) for x in sig];tau,ru=dens(lambda j:[Uy[i][j] for i in range(n)],K0,TU)
SI=[[fmpz_poly([rnd(z,sig[i]) for z in f]) for f in Sy[i]] for i in range(n)];UI=[[fmpz_poly([rnd(z,tau[j]) for z in Uy[i][j]]) for j in range(n)] for i in range(n)]
print('at',at,'b=2^-%d'%lb,'N',N,'N0',N0,'K0',K0,'| bits of the exact denominators S %d..%d, U %d..%d'%(min(rs),max(rs),min(ru),max(ru)),'| sig up to',max(x.bit_length() for x in sig),'tau',max(x.bit_length() for x in tau),flush=True)
# D, N_A in x (integers)
sub=X if at==0 else 1-X;den=fmpq_poly([1]);ent={}
for (i,j),(a,c) in M.items():
    f,g=(pq(a)*J[0])(sub)*X,(pq(c)*J[1])(sub);h=f.gcd(g);f,g=f//h,g//h;ent[i,j]=(f,g);den=den*g//den.gcd(g)
r_=val(den);NA={k:f*(den//g) for k,(f,g) in ent.items()};D=mk(den,r_,99);g=1
for f in [D]+list(NA.values()):
    for z in f.coeffs():g=lcm(g,int(z.q))
cg=0
from math import gcd
for f in [D]+list(NA.values()):
    for z in f.coeffs():cg=gcd(cg,int((z*g).p))
g=fmpq(g,cg);Dx=[int((z*g).p) for z in D.coeffs()];NX={k:[int((z*g).p) for z in f.coeffs()] for k,f in NA.items()};KK=max(len(Dx)-1,max(len(f) for f in NX.values())-1-r_)
DI=fmpz_poly([c<<(lb*(KK-k)) for k,c in enumerate(Dx)]);NI={q:fmpz_poly([c<<(lb*(KK+r_-k)) for k,c in enumerate(f)]) for q,f in NX.items()}
Ly={(i,l):L[i][l]*Fr(1,2**(lb*int(ev[i]-ev[l]))) for i in range(n) for l in range(n) if L[i][l]};dl=[ev[i].denominator for i in range(n)]
for (i,l),z in Ly.items():dl[i]=lcm(dl[i],(z*sig[i]/sig[l]).denominator)
LI={(i,l):int(z*sig[i]/sig[l]*dl[i]) for (i,l),z in Ly.items()}
yp=lambda k:fmpz_poly([0]*k+[1]);z0=fmpz_poly([])
def I1(i,j):
    s=SI[i][j];c=[int(x) for x in s.coeffs()];e=int((p+ev[i])*dl[i])
    a=fmpz_poly([(k*dl[i]-e)*x for k,x in enumerate(c)])
    for (i_,l),z in LI.items():
        if i_==i and SI[l][j]!=0:a-=yp(int(ev[i]-ev[l]))*z*SI[l][j]
    return yp(r_)*DI*a+dl[i]*sum((SI[i][k]*NI[k,j] for k in range(n) if (k,j) in NI and SI[i][k]!=0),z0)
def I2(i,j):return sum((SI[i][k]*UI[k][j] for k in range(n) if SI[i][k]!=0 and UI[k][j]!=0),z0)-(sig[i]*tau[j]*yp(p) if i==j else 0)
R1=[[I1(i,j) for j in range(n)] for i in range(n)];R2=[[I2(i,j) for j in range(n)] for i in range(n)];low=lambda f:next(i for i,c in enumerate(f.coeffs()) if c!=0)
k1=min(low(f) for r in R1 for f in r if f!=0);k2=min(low(f) for r in R2 for f in r if f!=0);mb=lambda f:max(abs(int(c)).bit_length() for c in f.coeffs()) if f!=0 else 0
e1=[[mb(f) for f in r] for r in R1];e2=[[mb(f) for f in r] for r in R2];l1=max(f.length() for r in R1 for f in r);l2=max(f.length() for r in R2 for f in r)
# row (r_a D_r) : r = b^-rho y^-rho (r_0 + r_1 log x)/D_r , times dx = b dy
sx=((1-X)*(1-X),X);si=(sx[1],sx[0]);one=fmpq_poly([1]);sg=((1-X*X),X);mu_=lambda a,c:(a[0]*c[0],a[1]*c[1]);add=lambda a,c:(a[0]*c[1]+c[0]*a[1],a[1]*c[1])
al=mu_(add((fmpq_poly([-5]),fmpq_poly([9])),mu_((fmpq_poly([4]),fmpq_poly([3])),si)),si);be=mu_(mu_(mu_(add((one,one),mu_((fmpq_poly([-2]),one),si)),mu_(sg,si)),(one,fmpq_poly([3]))),si)
Rw=[];dR=fmpq_poly([1])
for fac in (al,be):
    r={}
    for j,(a,c) in G.items():
        f,h=mu_(mu_(fac,(pq(a),pq(c))),J);f,h=f(sub),h(sub);hh=f.gcd(h);f,h=f//hh,h//hh;r[j]=(f,h);dR=dR*h//dR.gcd(h)
    Rw.append(r)
rho=val(dR);parts=[{j:f*(dR//h) for j,(f,h) in r.items()} for r in Rw]
if at==1:
    Lp=fmpq_poly([0]+[fmpq(1,k) for k in range(1,N+20)]);parts=[{j:parts[0].get(j,fmpq_poly([]))+parts[1].get(j,fmpq_poly([]))*Lp for j in G}]
else:parts[1]={j:-f for j,f in parts[1].items()}             # L = -log x
D1=mk(dR,rho,99);dmax=max([D1.degree()]+[f.degree() for r in parts for f in r.values()]);g=1
for f in [D1]+[f for r in parts for f in r.values()]:
    for z in f.coeffs():g=lcm(g,int(z.q))
cg=0
for f in [D1]+[f for r in parts for f in r.values()]:
    for z in f.coeffs():cg=gcd(cg,int((z*g).p))
g=fmpq(g,cg)
bi=lambda f:fmpz_poly([int((z*g).p)<<(lb*(dmax-k)) for k,z in enumerate(f.coeffs())]);DR=bi(D1);RI=[{j:bi(f) for j,f in r.items() if f!=0} for r in parts]
DR0=int(DR[0]);T3=N;I3=[]
# q_a = truncated quotient, exact below k3-..., rounded with denominators gq_j
dq=fmpq_poly([fmpq(int(c),DR0) for c in DR.coeffs()]);iD=iser(dq,T3)
for r in RI:
    o=[]
    for l in range(n):
        row=sum((f*UI[j][l] for j,f in r.items() if UI[j][l]!=0),z0)
        if row==0:o.append((1,z0,z0));continue
        qh=mk(fmpq_poly([fmpq(int(c),DR0) for c in row.coeffs()][:T3])*iD,0,T3);m=1
        ex=p+rho+3 if at==0 else K0-p+rho if False else K0
        for k in range(min(ex,qh.degree()+1)):m=lcm(m,int(qh[k].q))
        Q_=fmpz_poly([rnd(z,m) for z in qh.coeffs()]);o.append((m,Q_,m*row-DR*Q_))
    I3.append(o)
g1=min(low(z[2]) for o in I3 for z in o if z[2]!=0);l3=max(z[2].length() for o in I3 for z in o);e3=[[mb(z[2]) for z in o] for o in I3];gq=max(z[0].bit_length() for o in I3 for z in o)
wd=lambda it:max(mb(f) for f in it)+1
aS=wd(f for r in SI for f in r);aU=wd(f for r in UI for f in r);aN=wd([DI]+list(NI.values()));aR=wd([DR]+[f for r in RI for f in r.values()]);aQ=wd(z[1] for o in I3 for z in o)
ent_=lambda M:(sum(f!=0 for r in M for f in r),max(f.length() for r in M for f in r));mbit=lambda M,a:sum(f.length() for r in M for f in r)*a/1e6
print('  widths: S',aS,ent_(SI),'%.1f Mbit'%mbit(SI,aS),'| U',aU,ent_(UI),'%.1f Mbit'%mbit(UI,aU),'| D,N_A',aN,'length',KK+r_+1,'(x-form %d bits)'%max(abs(c).bit_length() for f in list(NX.values())+[Dx] for c in f),'| delta up to',max(x.bit_length() for x in dl),'L',max(abs(z).bit_length() for z in LI.values()),'| r',aR,'q',aQ,'g_j',gq)
print('  exact zeros: k =',k1,' p+g =',k2,' g1 =',g1,'| rho',rho,'p',p,'r',r_,'| lengths of residuals',l1,l2,l3,'| bits up to',max(map(max,e1)),max(map(max,e2)),max(map(max,e3)),round(time.time()-t0),'s',flush=True)
# ---------------- constants
fl=lambda a,c:float(Fr(a,c)) if a else 0.
cnt=lambda e,l,k:(2**e*(l-k) if e else 0);ab=lambda f:sum(abs(int(c)) for c in f.coeffs())
from mpmath import mp,mpf;mp.dps=60;Z=[mpf(x) for x in pickle.load(open('Z_%d_%d.pkl'%(at,lb),'rb'))];bf=mpf(2)**-lb
sv=[[sum(int(c) for c in f.coeffs()) for f in r] for r in SI];ga=np.array([abs(float(sum(mpf(sv[i][j])*Z[j] for j in range(n))/sig[i]*bf**-p)) for i in range(n)])      # gamma = S(1) Z , S = x^-p Sh(x) without the b^p
# convention: S_y := y^-p Sh(by) (so b^-p is left out), U_y : S_y U_y = 1 -> U_y = b^-p U
ga=ga*float(bf**p)
D0=int(DI[0]);de=1-sum(abs(int(c)) for c in list(DI.coeffs())[1:])/D0 if False else float(1-Fr(sum(abs(int(c)) for c in list(DI.coeffs())[1:]),abs(D0)))
Wm=np.array([[fl(cnt(e1[i][j],l1,k1),sig[i]*dl[i]*abs(D0)) for j in range(n)] for i in range(n)]);Um=np.array([[fl(ab(UI[i][j]),tau[j]) for j in range(n)] for i in range(n)]);Gm=np.array([[fl(cnt(e2[i][j],l2,k2),sig[i]*tau[j]) for j in range(n)] for i in range(n)])
Lm=np.zeros((n,n))
for (i,l),z in Ly.items():Lm[i,l]=float(z)
nil=nm['nil'];Lp_=[np.eye(n)]
for k in range(1,nil):Lp_.append(Lp_[-1]@Lm)
Lp_=[abs(x) for x in Lp_];lgb=lb*np.log(2)
DR1=1-sum(abs(int(c)) for c in list(DR.coeffs())[1:])/abs(DR0);sr=float(bf**(1-rho))
RU=[];EP=[]
for o in I3:
    RU.append(np.array([fl(ab(z[1]),z[0]*tau[j]) for j,z in enumerate(o)]))   # |q|, plus remainder
    EP.append(np.array([fl(cnt(mb(z[2]),l3,g1),abs(DR0)*z[0]*tau[j]) for j,z in enumerate(o)])/DR1)
RU=[(a+c)*sr for a,c in zip(RU,EP)];EP=[c*sr for c in EP]
if at==0:RU=[RU[0]+lgb*RU[1],RU[1]];EP=[EP[0]+lgb*EP[1],EP[1]]
from math import factorial,exp
Del=float(max(ev)-min(ev));e0=float(min(ev))
def bound(w,th,full=False):
    op=lambda M:(M@w/w).max();ro=lambda r:(r*w).sum();Ga=sum(op(Lp_[k])/th**k for k in range(nil));om,up,ka=op(Wm),op(Um),op(Gm);mu=k1-r_-p-Del-2*th;q=rho-e0+2*th;nu=g1-q
    bg=(ga/w).max()
    if ka>=.5 or mu<=0 or q>=mu+1 or nu<=-1:return 1e300 if not full else None
    h=Ga**2*om*up/(1-ka)/de
    if h/mu>1:return 1e200*h
    K=h*bg*exp(h/mu)/mu;t1=Ga*sum(factorial(k)/th**k*ro(r) for k,r in enumerate(RU))/(1-ka)*K/(mu-q+1);t2=Ga*sum(factorial(k)/th**k*(ro(x)+ro(r)*ka/(1-ka)) for k,(r,x) in enumerate(zip(RU,EP)))*(bg+K)/(nu+1);t3=K*sum(factorial(k)/th**k*ro(r) for k,r in enumerate(RU))*Ga
    return dict(th=th,Gamma=Ga,om=om,up=up,ka=ka,de=de,mu=mu,q=q,nu=nu,gamma=bg,h=h,kappa=K,row=[ro(r) for r in RU],row_rem=[ro(r) for r in EP],terms=(t1,t2,t3),err=t1+t2+t3) if full else t1+t2+t3
best=None
for th in (.1,.2,.3,.5,1.,1.5):
    M_=Wm@Um
    for c in (3,30,1000):
        A_=sum(Lp_[1:])/4+M_/(c*max(abs(np.linalg.eigvals(M_)))+1e-300)
        s=max(abs(np.linalg.eigvals(A_)));A_=A_/(max(1,s/.9));w=np.abs(np.linalg.solve(np.eye(n)-A_,ga+1e-8*ga.max()))+1e-30*ga.max();f=bound(w,th)
        if best is None or f<best[0]:best=(f,w,th)
import random;random.seed(1);f,w,th=best;st=3.
for sweep in range(40):
    im=False
    for i in random.sample(range(n),n):
        for m in (st,1/st):
            w2=w.copy();w2[i]*=m;f2=bound(w2,th)
            if f2<f:f,w,im=f2,w2,True
    for t in (th*1.2,th/1.2):
        f2=bound(w,t)
        if f2<f:f,th,im=f2,t,True
    if not im:
        st=st**.5
        if st<1.05:break
q_=bound(w,th,True)
if q_ is None:print('  hypotheses fail: mu',k1-r_-p-Del,'- 2 th, q',rho-e0,'+ 2 th, g1',g1)
else:print('  constants of `integral` (weights',' %.1e..%.1e):'%(w.min(),w.max()),{k:(['%.2e'%z for z in v] if isinstance(v,(list,tuple)) else '%.3g'%v) for k,v in q_.items()},'\n  ERROR of the integral before the factor 1/4: %.2e'%q_['err'],round(time.time()-t0),'s')
if os.environ.get('SAVE'):pickle.dump(dict(at=at,lb=lb,N=N,p=p,r=r_,rho=rho,ev=[str(z) for z in ev],SI=[[[int(c) for c in f.coeffs()] for f in r] for r in SI],UI=[[[int(c) for c in f.coeffs()] for f in r] for r in UI],sig=sig,tau=tau,dl=dl,LI=LI,Dx=Dx,NX=NX,KK=KK,k1=k1,k2=k2,g1=g1,l1=l1,l2=l2,l3=l3,e1=e1,e2=e2,e3=e3,aS=aS,aU=aU,aN=aN,aR=aR,aQ=aQ,dmax=dmax,DRX=[int((z*g).p) for z in D1.coeffs()],RX=[{j:[int((z*g).p) for z in f.coeffs()] for j,f in r.items() if f!=0} for r in parts],DR=[int(c) for c in DR.coeffs()],RI=[{j:[int(c) for c in f.coeffs()] for j,f in r.items()} for r in RI],I3=[[(z[0],[int(c) for c in z[1].coeffs()]) for z in o] for o in I3],w=[float(x) for x in w],th=th,const=q_),open(os.environ['SAVE'],'wb'))
