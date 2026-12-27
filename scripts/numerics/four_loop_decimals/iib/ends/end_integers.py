"""The integer data of one end and all integer tests repeated in Python.  usage: end_integers.py PICKLE DIR BLOCKS TL   (environment SIGX, TX, NAME, Z)  Writes data2_*.pkl."""
import sys,pickle,os,re
from fractions import Fraction as F
from math import lcm,gcd,log2,factorial
import numpy as np
z=pickle.load(open(sys.argv[1],'rb'));O=sys.argv[2];B=int(sys.argv[3]);tL=int(sys.argv[4]);os.makedirs(O,exist_ok=True);at=z['at'];lb=z['lb'];SI,UI=z['SI'],z['UI'];n=len(SI)
P=z.get('order') or ([40,47]+[i for i in range(54) if i not in (40,47)]);ev=[F(x) for x in z['ev']]       # order of the functions, the same everywhere
bl=lambda x:abs(x).bit_length();tb=lambda c,q:(1+max(bl(x) for x in c)) if any(c) else 0
S=[[SI[i][k] for k in P] for i in range(n)];U=[[UI[k][j] for k in P] for j in range(n)]                       # rows of S, columns of U
sD=1 if z['Dx'][0]>0 else -1;K=z['KK'];r=z['r'];D=[sD*c<<(lb*(K-k)) for k,c in enumerate(z['Dx'])];ix={k:a for a,k in enumerate(P)}
N=[[[] for _ in range(n)] for _ in range(n)]                                                                # N[j][i]
for (i,j),c in z['NX'].items():N[ix[j]][ix[i]]=[sD*x<<(lb*(K+r-k)) for k,x in enumerate(c)]
tau=[a*b for a,b in zip(z['sig'],z['tau'])];kap=z['dl'];p=z['p'];h=int(-2*min(ev));f=[int(2*e)+h for e in ev]
res=[[(0,0,0)]*n for _ in range(n)]
for i in range(n):
    c=int((p+ev[i])*kap[i]);res[i][i]=(0,max(c,0),max(-c,0))
for (i,l),c in z['LI'].items():res[i][l]=(int(ev[i]-ev[l]),max(c,0),max(-c,0))
k,g=z['k1'],z['k2']-p
# e1,e2 of gen2 are bit lengths by function numbering: permute columns
eW=[[ (z['e1'][i][q]+1 if z['e1'][i][q] else 0) for q in P] for i in range(n)];nW=z['l1']-k;eG=[[(x+1 if x else 0) for x in r_] for r_ in z['e2']];nG=z['l2']-(p+g)
nU=max(len(c) for u in U for c in u);eU=[[tb(U[j][i],0) for j in range(n)] for i in range(n)];bd=lambda N_,t:N_<<(t-1) if t else 0
nD=len(D)-1;eD=tb(D[1:],1);d=D[0];assert bd(nD,eD)+1<=d
# row: R_a , common scale sc
from flint import fmpz_poly,fmpq
dm=z['dmax'];sR=1 if z['DRX'][0]>0 else -1;DR=[sR*c<<(lb*(dm-k_)) for k_,c in enumerate(z['DRX'])];sc=1
for o in z['I3']:
    for q in o:sc=lcm(sc,q[0])
sc<<=int(os.environ.get('SIGX','12'))
if at==0 and len(z['RX'])==2:RX_=[z['RX'][0],z['RX'][1],{j:[-lb*x for x in c] for j,c in z['RX'][1].items()},{}];KL,CF=2,2       # log x = log y - lb log 2 ; index a K + k
else:RX_=z['RX'];KL,CF=len(RX_),1
R=[];Qr=[];rem=[];DP=fmpz_poly(DR);rho=z['rho'];g1=z['g1'];T3=max(len(q[1]) for o in z["I3"] for q in o)+int(os.environ.get("TX","14"))
for a,rx in enumerate(RX_):
    row=[[] for _ in range(n)]
    for j,c in rx.items():row[ix[j]]=[sc*sR*x<<(lb*(dm-k_)) for k_,x in enumerate(c)]
    R.append(row);qs=[];rs=[]
    for j in range(n):
        t=sum((fmpz_poly(row[i])*fmpz_poly(U[j][i]) for i in range(n) if row[i] and U[j][i]),fmpz_poly([]));w_=[int(x) for x in t.coeffs()][:T3];q=[]
        # power series division with rounding: exact as long as the division is exact
        for m in range(len(w_)):
            a_=w_[m];b_=DR[0];v=(2*a_+b_)//(2*b_);q.append(v)
            for s_ in range(1,min(len(DR),len(w_)-m)):w_[m+s_]-=v*DR[s_]
        qp=fmpz_poly(q);qs.append([int(x) for x in qp.coeffs()]);rs.append([int(x) for x in (t-DP*qp).coeffs()])
    Qr.append(qs);rem.append(rs)
low=lambda c:next(i for i,x in enumerate(c) if x)
g1=min(low(c) for o in rem for c in o if any(c));nE=max(len(c) for o in rem for c in o)-g1;eE=[[tb(c,0) for c in o] for o in rem];pole=max(int(2*(rho-low(c)-ev[j])) for o in Qr for j,c in enumerate(o) if any(c))
T=max(len(c) for o in Qr for c in o);eQ=[[tb(c,0) for c in o] for o in Qr];nDR=len(DR)-1;eDR=tb(DR[1:],1);dR=DR[0];assert bd(nDR,eDR)+1<=dR
# weights
fl=lambda a,b:float(F(a,b));Lm=np.zeros((n,n))
for (i,l),c in z['LI'].items():Lm[i,l]=abs(fl(c*z['sig'][l],kap[i]*z['sig'][i]))                         # natural rows
W1=np.array([[fl(bd(nW,eW[i][j]),kap[i]*z['sig'][i]) for j in range(n)] for i in range(n)]);U1=np.array([[fl(bd(nU,eU[i][j]),z['tau'][j]) for j in range(n)] for i in range(n)]);A=W1@U1/float(d-bd(nD,eD))
G1=np.array([[fl(bd(nG,eG[i][j]),tau[j])*(z['sig'][j]/z['sig'][i]) for j in range(n)] for i in range(n)]);th=2/2**tL
q1=[np.array([fl(bd(T,eQ[a][j]),sc*z['tau'][j]) for j in range(n)]) for a in range(len(R))];E1=[np.array([fl(bd(nE,eE[a][j]),sc*z['tau'][j]) for j in range(n)])/float(dR-bd(nDR,eDR)) for a in range(len(R))]
from mpmath import mp,mpf;mp.dps=60;Zv=[mpf(x) for x in pickle.load(open(os.environ.get('Z') or 'Z_%d_%d.pkl'%(at,lb),'rb'))]
gam=np.array([abs(float(sum(mpf(sum(SI[i][j]))*Zv[j] for j in range(n))/z['sig'][i])) for i in range(n)])
Li=np.linalg.inv(np.eye(n)-1.02*2**tL*Lm)                                            # nilpotent: finite sum, nonnegative
def obj(lg):
    w=Li@np.exp(lg);return np.log((A@w/w).max())+np.log(sum(factorial(a%KL)/th**(a%KL)*(q@w) for a,q in enumerate(q1)))+np.log((gam/w).max())
import random;random.seed(2);lg=np.log(gam+1e-9*gam.max());o=obj(lg);st=2.
while st>.05:
    im=False
    for i in random.sample(range(n),n):
        for s_ in (st,-st):
            l2=lg.copy();l2[i]+=s_;o2=obj(l2)
            if o2<o-1e-9:lg,o,im=l2,o2,True
    if not im:st/=2
w=Li@np.exp(lg);sh=max(0,int(max(log2(z['tau'][i])-log2(w[i]) for i in range(n)))+12)
wt=[max(1,int(F(float(w[i]))*2**sh/z['tau'][i])) for i in range(n)];wn=[a*b for a,b in zip(tau,wt)];vn=[sum(bd(nU,eU[i][j])*wt[j] for j in range(n)) for i in range(n)]
# integer tests as in testRow, testNorm ; largest admissible tW, tG, tQ, tE
def fit(lhs,rhs):                                   # largest t with 2^t lhs <= rhs
    t=300
    while t>=0 and lhs<<t>rhs:t-=1
    return t
big=lambda pairs:min((rr//l).bit_length()-1 if l else 10**6 for l,rr in pairs)
assert all((sum((res[i][j][1]+res[i][j][2])*wn[j] for j in range(n) if j!=i)<<tL)<=kap[i]*wn[i] for i in range(n)),'tL'
tW=big([(sum(bd(nW,eW[i][j])*vn[j] for j in range(n)),kap[i]*wn[i]*d) for i in range(n)]);tG=big([(sum(bd(nG,eG[i][j])*wt[j] for j in range(n)),wn[i]) for i in range(n)])
qs_=[sum(bd(T,eQ[a][j])*wt[j] for j in range(n)) for a in range(len(R))];tQ=max(0,max(-(-x//sc).bit_length() if x>0 else 0 for x in qs_));tQ=max((x//sc+1).bit_length() for x in qs_);es=[sum(bd(nE,eE[a][j])*wt[j] for j in range(n)) for a in range(len(R))];tE=big([(x,sc*(dR-bd(nDR,eDR))) for x in es])
M=1
for x in kap:M=lcm(M,x)
Lz=[[(res[i][j][1]-res[i][j][2])*(M//kap[i]) if i!=j else 0 for j in range(n)] for i in range(n)];sq=0;Y=Lz
while any(any(x) for x in Y):Y=[[sum(Y[i][l]*Y[l][j] for l in range(n) if Y[i][l] and Y[l][j]) for j in range(n)] for i in range(n)];sq+=1
bi=lambda M_:1+max(bl(x) for r_ in M_ for c in r_ for x in (c or [0]));a,b,u=bi(S),max(bi(N),bi([[D]])),bi(U);aR,bR=max(bi(R),bi([[DR]])),bi(Qr)
m_=lambda c,wd:len(c)<<wd;m1=0
for i in range(n):
    for j in range(n):
        x=m_(D,b)*(kap[i]*len(S[i][j])*m_(S[i][j],a)+sum((res[i][l][1]+res[i][l][2])*m_(S[l][j],a) for l in range(n)))+kap[i]*sum(m_(S[i][l],a)*m_(N[j][l],b) for l in range(n));m1=max(m1,x)
m2=max(sum(m_(S[i][l],a)*m_(U[j][l],u) for l in range(n))+tau[j] for i in range(n) for j in range(n));m4=max(sum(m_(R[a_][l],aR)*m_(U[j][l],u) for l in range(n))+m_(DR,aR)*m_(Qr[a_][j],bR) for a_ in range(len(R)) for j in range(n))
wd=max(bl(x) for x in (m1,m2,m4))+1;wd=max(wd,max(max(map(max,t)) for t in (eW,eG,eU,eE,eQ))+2)
# final constants (floating) : theorem `Data.integral`
mu=k-r-p-(max(f)-min(f))/2-2*th;gb=max(mpf(float(gam[i]))*z['sig'][i]*mpf(2)**0/wn[i] for i in range(n));H=4*mpf(2)**-tW/(1-mpf(2)**-tG)*d/(d-bd(nD,eD));Mc=2*sum(factorial(a_)/th**a_ for a_ in range(KL))*mpf(2)**tQ;Nc=2*sum(factorial(a_)/th**a_ for a_ in range(KL))*(mpf(2)**-tE+(mpf(2)**tQ+mpf(2)**-tE)*mpf(2)**-tG/(1-mpf(2)**-tG))
kp=3*H*gb/mu;nu=g1-(rho-min(ev)+2*th);t1=(Mc+Nc)*kp/(mu-(pole/2+2*th)+1);t2=Nc*(gb+kp)/(nu+1);pre=mpf(2)**(lb*(rho-1));lgf=1+0.6931
t3=kp*sum(2.**0*factorial(a_) for a_ in range(KL))*mpf(2)**tQ
assert min(tW,tG,tE)>=0,(tW,tG,tE)
print('conditions: mu %.2f > 0: %s | pole/2+2th=%.2f < mu+1: %s | nu=%.2f > -1: %s | 2rho+h<=2g1+lo+pole: %s'%(mu,mu>0,pole/2+2*th,pole/2+2*th<mu+1,nu,nu>-1,2*rho+h<=2*g1+min(f)+pole))
print('Data: n %d w %d a %d b %d u %d p %d r %d k %d g %d h %d nW %d nG %d nU %d tW %d tG %d tL %d nD %d eD %d (d: %d bits) sq %d M %d bits, wt up to %d bits'%(n,wd,a,b,u,p,r,k,g,h,nW,nG,nU,tW,tG,tL,nD,eD,bl(d),sq,bl(M),max(map(bl,wt))))
print('RowData: rho %d pole %d K %d T %d g %d a %d b %d nD %d eD %d nE %d tQ %d tE %d sig %d bits ; prefactor of the integral 2^%d'%(rho,pole,len(R),T,g1,aR,bR,nDR,eDR,nE,tQ,tE,bl(sc),lb*(rho-1)))
print('error with the prefactor, before 1/4, start values exact (third term: estimate): %s + %s + %s'%(mp.nstr(t1*pre*(lgf if at==0 else 1),3),mp.nstr(t2*pre*(lgf if at==0 else 1),3),mp.nstr(t3*pre*(lgf if at==0 else 1),3)),flush=True)
data=dict(n=n,w=wd,a=a,b=b,u=u,p=p,r=r,k=k,g=g,S=S,N=N,U=U,D=D,kap=kap,res=res,f=f,h=h,tau=tau,wt=wt,nW=nW,eW=eW,nG=nG,eG=eG,nU=nU,eU=eU,tW=tW,tG=tG,tL=tL,d=d,nD=nD,eD=eD,M=M,sq=sq,order=P,lb=lb,
 row=dict(rho=rho,pole=pole,K=KL,C=CF,T=T,g=g1,a=aR,b=bR,R=R,D=DR,d=dR,nD=nDR,eD=eDR,sig=sc,q=Qr,eQ=eQ,nE=nE,eE=eE,tQ=tQ,tE=tE,prefactor_log2=lb*(rho-1)))
pickle.dump(data,open(os.path.dirname(os.path.abspath(sys.argv[1]))+'/data2_'+(os.environ.get('NAME') or str(at))+'.pkl','wb'))
