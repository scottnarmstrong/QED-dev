"""Truncated series at one end in t with all residuals.  usage: t_data.py AT N N0 TS   Writes end16_AT.pkl."""
import sys,pickle,time,ast
from fractions import Fraction as Fr
from math import lcm,gcd
import numpy as np
from flint import fmpq,fmpq_mat,fmpq_poly,fmpz_poly
C_='';at,N,N0,TS=map(int,sys.argv[1:5]);t0=time.time();n=16
b=Fr(1,3) if at else Fr(1,32); bq=fmpq(b.numerator,b.denominator)
d=pickle.load(open(C_+'nf_%d.pkl'%at,'rb'));nm=pickle.load(open(C_+'normal16_%d.pkl'%at,'rb'))
lst=lambda v:ast.literal_eval(v) if isinstance(v,str) else v
Cm=[[Fr(z) for z in r] for r in lst(nm['C'])];L=[[Fr(z) for z in r] for r in lst(nm['L'])];ev=[int(Fr(z)) for z in nm['ev']];p=d['S'];NS=len(d['Sk']);assert [int(Fr(z)) for z in d['ev']]==ev
fq=lambda z:fmpq(Fr(z).numerator,Fr(z).denominator)
def pz(s):
    a=s.split('/');return fmpq(int(a[0]),int(a[1]) if len(a)>1 else 1)
Sk=[fmpq_mat(n,n,[pz(z) for z in m])*bq**k for k,m in enumerate(d['Sk'])]     # y-form
# rows changed: S_il -> sum_l y^(e_i-e_l) b^(e_i-e_l) C_il S_l ; multiplication of rows by constants keeps b^(e_i-e_l) harmless
sh=lambda i,l:ev[i]-ev[l]
def zero():return fmpq_mat(n,n)
Cd={}
for i in range(n):
    for l in range(n):
        if Cm[i][l]:assert sh(i,l)>=0;Cd.setdefault(sh(i,l),zero())[i,l]=fq(Cm[i][l])*bq**sh(i,l)
Sn=[]
for k in range(NS):
    m=zero()
    for q,c in Cd.items():
        if k>=q:m=m+c*Sk[k-q]
    Sn.append(m)
Ly={(i,l):fq(L[i][l])*bq**sh(i,l) for i in range(n) for l in range(n) if L[i][l]}
print('S in new rows',round(time.time()-t0,1),'s',flush=True)
# inverse: S(y) U(y) = y^p.   exact for N0+p orders by linear algebra, then approximate with PR bits
PR=TS+200
fx=lambda z:(int(z.p)<<PR)//int(z.q)
po=lambda Mk,K:[[fmpz_poly([fx(m[i,j]) for m in Mk[:K]]) for j in range(n)] for i in range(n)]
if p==0:
    K0=min(N0+4,NS);I0=Sn[0].inv();Ue=[I0]
    for k in range(1,K0):
        m=zero()
        for a in range(1,k+1):m=m+Sn[a]*Ue[k-a]
        Ue.append(-(I0*m))
else:                                                         # local inverse by the exact routine of endcond.py
    src=open('end_series.py').read();ends=open('end_lattice.py').read();X=fmpq_poly([0,1]);val=lambda f:next(i for i in range(f.degree()+1) if f[i]!=0);mk=lambda f,a,m:fmpq_poly([f[i] for i in range(a,min(m+a,f.degree()+1))]);O=zero()
    NM=NS if '--full' in sys.argv else N0+12
    exec(ends[ends.index("def iser"):ends.index("def ser")]);exec(src[src.index("def inv_series"):src.index("p,Uk=inv_series(Sk)")].replace("range(10)]","range(NM)]"))
    pp,Uk=inv_series(Sn[:NM]);assert pp+p>=0;Ue=([O]*(pp+p)+Uk)
    # orders that are correct: the inverse of a truncation
    K0=N0+4;print('pole of the inverse',-pp,'orders',len(Ue))
def mulm(A,B,K,s=PR):
    o=[]
    for i in range(n):
        r=[]
        for j in range(n):
            f=fmpz_poly([])
            for l in range(n):
                if A[i][l]!=0 and B[l][j]!=0:f+=A[i][l]*B[l][j]
            r.append(fmpz_poly([int(c)>>s for c in f.coeffs()[:K]]))
        o.append(r)
    return o
SA=po(Sn,NS)
if p==0:
    U=po(Ue,K0);K=K0
    while K<NS:
        K=min(2*K,NS);E=mulm(SA,U,K)                           # U <- U (2 - S U)
        E=[[-E[i][j]+(fmpz_poly([2<<PR]) if i==j else 0) for j in range(n)] for i in range(n)];U=mulm(U,E,K)
else:                                                          # S U = y^p :  with V exact to K0 orders,  U <- 2U - U (S U) / y^p
    U=po(Ue,K0);K=K0
    while K<NS-p:
        K=min(2*K-2*p-2,NS-p);E=mulm(SA,U,K+p+p);E=[[fmpz_poly(E[i][j].coeffs()[p:]) for j in range(n)] for i in range(n)]
        E=[[-E[i][j]+(fmpz_poly([2<<PR]) if i==j else 0) for j in range(n)] for i in range(n)];U=mulm(U,E,K)
print('U',round(time.time()-t0,1),'s',flush=True)
def dens(get,K):
    o=[]
    for a in range(n):
        m=1
        for k in range(K):
            for j in range(n):m=lcm(m,int(get(k,a,j).q))
        o.append(m)
    return o
rnd=lambda z,D:(2*int(z.p)*D+int(z.q))//(2*int(z.q))
sig0=dens(lambda k,i,j:Sn[k][i,j],N0);tau0=dens(lambda k,j,i:Ue[k][i,j],N0)
sig=[x<<max(0,TS-x.bit_length()) for x in sig0];tau=[x<<max(0,TS-x.bit_length()) for x in tau0]
tr=lambda l:l[:max([k+1 for k,c in enumerate(l) if c],default=0)]
SI=[[fmpz_poly(tr([rnd(Sn[k][i,j],sig[i]) for k in range(N)])) for j in range(n)] for i in range(n)]
UI=[[fmpz_poly(tr([rnd(Ue[k][i,j],tau[j]) if k<N0 else ((int(U[i][j][k])*tau[j]+(1<<(PR-1)))>>PR if k<=U[i][j].degree() else 0) for k in range(N)])) for j in range(n)] for i in range(n)]
def flat(D):
    """D times a polynomial E close to D(0)/D with few bits, of the lowest degree such that deg * 2^(bits) of the tail is below D(0)/4"""
    for e in range(0,16):
        c=[fmpq(1)]
        for i in range(1,e+1):c.append(-sum((D[j]*c[i-j] for j in range(1,min(i,D.degree())+1)),fmpq(0))/D[0])
        E=fmpq_poly([fmpq(round(float(int(x.p)/int(x.q))*256),256) for x in c]);G=D*E;m=max([abs(float(int(G[i].p)/int(G[i].q))) for i in range(1,G.degree()+1)]+[0])/abs(float(int(G[0].p)/int(G[0].q)))
        if 2*G.degree()*m<.25:return G,E
    raise SystemExit('flat')
# system  y Z' = N/(y^r D) Z  in y
M={k:(fmpq_poly([pz(z) for z in a]),fmpq_poly([pz(z) for z in c])) for k,(a,c) in d['M'].items()};y=fmpq_poly([0,bq]);den=fmpq_poly([1]);ent={}
for k,(f,g) in M.items():
    f,g=f(y)*y,g(y);h=f.gcd(g);f,g=f//h,g//h;ent[k]=(f,g);den=den*(g//den.gcd(g))
r_=next(i for i in range(den.degree()+1) if den[i]!=0);NA={k:f*(den//g) for k,(f,g) in ent.items()};D=fmpq_poly(den.coeffs()[r_:]);D,FE=flat(D);NA={k:f*FE for k,f in NA.items()};g=1
for f in [D]+list(NA.values()):
    for z in f.coeffs():g=lcm(g,int(z.q))
cg=0
for f in [D]+list(NA.values()):
    for z in f.coeffs():cg=gcd(cg,int((z*g).p))
g=fmpq(g,cg)*(1 if D[0]>0 else -1);it=lambda f:fmpz_poly([int((z*g).p) for z in f.coeffs()]);DI=it(D);NI={k:it(f) for k,f in NA.items()}
dl=[1]*n
for (i,l),z in Ly.items():dl[i]=lcm(dl[i],int((z*fmpq(sig[i],sig[l])).q))
LI={(i,l):int((z*fmpq(sig[i],sig[l])*dl[i]).p) for (i,l),z in Ly.items()}
yp=lambda k:fmpz_poly([0]*k+[1]);z0=fmpz_poly([])
def I1(i,j):
    a=fmpz_poly([(k-(p+ev[i]))*dl[i]*int(x) for k,x in enumerate(SI[i][j].coeffs())])
    for (i_,l),z in LI.items():
        if i_==i:a-=yp(sh(i,l))*z*SI[l][j]
    return yp(r_)*DI*a+dl[i]*sum((SI[i][k]*NI[k,j] for k in range(n) if (k,j) in NI),z0)
def I2(i,j):return sum((SI[i][k]*UI[k][j] for k in range(n)),z0)-(sig[i]*tau[j]*yp(p) if i==j else 0)
R1=[[I1(i,j) for j in range(n)] for i in range(n)];R2=[[I2(i,j) for j in range(n)] for i in range(n)]
low=lambda f:next(i for i,c in enumerate(f.coeffs()) if c!=0);mb=lambda f:max(abs(int(c)).bit_length() for c in f.coeffs()) if f!=0 else 0
k1=min(low(f) for r in R1 for f in r if f!=0);k2=min(low(f) for r in R2 for f in r if f!=0)
print('exact zeros: system k',k1,' inverse p+g',k2,'| p',p,'r',r_,'D',[int(c) for c in DI.coeffs()][:3],'deg',DI.degree(),'N deg',max(f.degree() for f in NI.values()),'bits',max(mb(f) for f in list(NI.values())+[DI]))
# where is the largest residual, relative: orders below N from rounding, above from truncation
rel=lambda R,f:max(float(f(i,j,R[i][j],lo,hi)) for i in range(n) for j in range(n) for lo,hi in [(0,0)])
def prof(R,sc):
    o={}
    for i in range(n):
        for j in range(n):
            s=sc(i,j)
            for k,c in enumerate(R[i][j].coeffs()):
                if c!=0:o[k]=max(o.get(k,-9999),abs(int(c)).bit_length()-s)
    return o
q1=prof(R1,lambda i,j:sig[i].bit_length()+dl[i].bit_length()+int(DI[0]).bit_length());q2=prof(R2,lambda i,j:sig[i].bit_length()+tau[j].bit_length())
print('relative size log2 of the residual coefficients: system',{k:q1[k] for k in sorted(q1) if k%25==0 or k in(k1,N-1,N,N+1)});print('   inverse',{k:q2[k] for k in sorted(q2) if k%25==0 or k in(k2,N-1,N,N+1)})
nz=lambda M:(sum(f!=0 for r in M for f in r),max(mb(f) for r in M for f in r)+1,sum(f.length()*0+sum(abs(int(c)).bit_length()+1 for c in f.coeffs()) for r in M for f in r)/1e6)
print('S entries, bits, Mbit',nz(SI),'U',nz(UI),'sig bits before',max(x.bit_length() for x in sig0),'tau',max(x.bit_length() for x in tau0),'dl',max(dl).bit_length(),'time',round(time.time()-t0,1))
pickle.dump(dict(at=at,N=N,N0=N0,p=p,r=r_,ev=ev,SI=[[[int(c) for c in f.coeffs()] for f in r] for r in SI],UI=[[[int(c) for c in f.coeffs()] for f in r] for r in UI],sig=sig,tau=tau,dl=dl,LI=LI,D=[int(c) for c in DI.coeffs()],NI={k:[int(c) for c in f.coeffs()] for k,f in NI.items()},FE=[str(c) for c in FE.coeffs()],k1=k1,k2=k2,l1=max(f.length() for r in R1 for f in r),l2=max(f.length() for r in R2 for f in r),e1=[[mb(f) for f in r] for r in R1],e2=[[mb(f) for f in r] for r in R2],nil=nm['nil']),open(C_+'end16_%d.pkl'%at,'wb'))
