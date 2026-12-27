"""Data of the series at an end (data_<end>); arguments: end, shift, orders and bits."""
import sys,store,math,random,time; from math import lcm,log2,gcd; from fractions import Fraction as F
import numpy as np; import flint as fl; from flint import fmpz_poly,fmpq_poly,fmpq
at,SH,N,NS,NU,TS,tL=map(int,sys.argv[1:8]); t0=time.time(); n=30; HERE='@W@/id/dec/num/'
d=store.load(open(HERE+'nf_%d.json'%at,'r')); ev=d['ev']; N_,names,g_,Dl,Nm=store.load(open(HERE+'sysy.json','r')); assert len(d['S'])>=N
def fr(z): a=(z+'/1').split('/')[:2]; return int(a[0]),int(a[1])
bl=lambda x:abs(int(x)).bit_length(); bd=lambda N,t:N<<(t-1) if t else 0; tb=lambda c:(1+max(bl(x) for x in c)) if any(c) else 0
S=[[[None]*N for j in range(n)] for i in range(n)]; U=[[[None]*N for j in range(n)] for i in range(n)]
for k in range(N):
    for i in range(n):
        for j in range(n):
            a,b=fr(d['S'][k][i*n+j]); S[i][j][k]=(a,b<<(SH*k)); a,b=fr(d['U'][k][i*n+j]); U[i][j][k]=(a,b<<(SH*k))
def red(z): g=gcd(*z); return (z[0]//g,z[1]//g) if g else z
sig0=[1]*n; tau0=[1]*n
for i in range(n):
    for j in range(n):
        for k in range(NS): sig0[i]=lcm(sig0[i],red(S[i][j][k])[1])
        for k in range(NU): tau0[j]=lcm(tau0[j],red(U[i][j][k])[1])
sg=[x<<max(0,TS-x.bit_length()) for x in sig0]; tu=[x<<max(0,TS-x.bit_length()) for x in tau0]
rnd=lambda z,D:(2*z[0]*D+z[1])//(2*z[1])
def tr(l):
    while l and l[-1]==0: l.pop()
    return l
SI=[[tr([rnd(S[i][j][k],sg[i]) for k in range(N)]) for j in range(n)] for i in range(n)]; UI=[[tr([rnd(U[i][j][k],tu[j]) for k in range(N)]) for j in range(n)] for i in range(n)]
Lz={}
for i in range(n):
    for j in range(n):
        t=ev[i]-ev[j]
        if i!=j and t>=0:
            z=d['nil'][i*n+j] if t==0 else (d['N'][t][i*n+j] if t in d['N'] else '0'); a,b=fr(z)
            if a: Lz[i,j]=F(a,b<<(SH*t))*F(sg[i],sg[j])
kap=[1]*n
for (i,j),z in Lz.items(): kap[i]=lcm(kap[i],z.denominator)
LI={k:int(z*kap[k[0]]) for k,z in Lz.items()}
rev=lambda c:[int(a) for a in fmpz_poly(c)(fmpz_poly([1,-1])).coeffs()]
E=Dl if at==0 else [-a for a in rev(Dl)]; M=dict(Nm) if at==0 else {k:rev(c) for k,c in Nm.items()}; E=E[1:]
if E[0]<0: E=[-a for a in E]; M={k:[-a for a in c] for k,c in M.items()}
sc=lambda c:fmpq_poly([fmpq(int(a),1<<(SH*k)) for k,a in enumerate(c)])
def flat(D):
    for e in range(0,16):
        c=[fmpq(1)]
        for i in range(1,e+1): c.append(-sum((D[j]*c[i-j] for j in range(1,min(i,D.degree())+1)),fmpq(0))/D[0])
        G_=fmpq_poly([fmpq(round(float(int(x.p)/int(x.q))*256),256) for x in c]); G=D*G_; m=max([abs(float(int(G[i].p)/int(G[i].q))) for i in range(1,G.degree()+1)]+[0])/abs(float(int(G[0].p)/int(G[0].q)))
        if 2*G.degree()*m<.25: return G,G_
    raise SystemExit('flat')
D,FE=flat(sc(E)); NA={k:sc(c)*FE for k,c in M.items()}; g=1
for f in [D]+list(NA.values()):
    for z in f.coeffs(): g=lcm(g,int(z.q))
cg=0
for f in [D]+list(NA.values()):
    for z in f.coeffs(): cg=gcd(cg,int((z*g).p))
it=lambda f:[int((z*g).p)//cg for z in f.coeffs()]; DI=it(D); NI={k:it(f) for k,f in NA.items()}
P_=fmpz_poly; SP=[[P_(c) for c in r] for r in SI]; UP=[[P_(c) for c in r] for r in UI]; NP={k:P_(c) for k,c in NI.items()}; DP=P_(DI); yp=lambda k:P_([0]*k+[1]); z0=P_([])
def I1(i,j):
    a=P_([(k-ev[i])*kap[i]*int(x) for k,x in enumerate(SI[i][j])])
    for l in range(n):
        if (i,l) in LI and SI[l][j]: a-=yp(ev[i]-ev[l])*LI[i,l]*SP[l][j]
    return DP*a+kap[i]*sum((SP[i][k]*NP[k,j] for k in range(n) if (k,j) in NP and SI[i][k]),z0)
R1=[[I1(i,j) for j in range(n)] for i in range(n)]; R2=[[sum((SP[i][k]*UP[k][j] for k in range(n) if SI[i][k] and UI[k][j]),z0)-(sg[i]*tu[j] if i==j else 0) for j in range(n)] for i in range(n)]
low=lambda f:next(i for i,c in enumerate(f.coeffs()) if c!=0); k=min(low(f) for r in R1 for f in r if f!=0); gg=min(low(f) for r in R2 for f in r if f!=0)
print('exact below: system k',k,'inverse g',gg,'| deg D',len(DI)-1,'bits',max(map(bl,DI)),'N deg',max(len(c)-1 for c in NI.values()),'bits',max(bl(x) for c in NI.values() for x in c),'%.0fs'%(time.time()-t0),flush=True)
e1=[[tb([int(c) for c in f.coeffs()]) for f in r] for r in R1]; eG=[[tb([int(c) for c in f.coeffs()]) for f in r] for r in R2]
nW=max(f.degree() for r in R1 for f in r)+1-k; nG=max(f.degree() for r in R2 for f in r)+1-gg
Uc=[[UI[i][j] for i in range(n)] for j in range(n)]; Nc=[[NI.get((i,j),[]) for i in range(n)] for j in range(n)]; nU=max(len(c) for u in Uc for c in u); eU=[[tb(Uc[j][i]) for j in range(n)] for i in range(n)]
p=r=0; nD=len(DI)-1; eD=tb(DI[1:]); d0=DI[0]; assert bd(nD,eD)+1<=d0; tau=[a*b for a,b in zip(sg,tu)]; h=-2*min(ev); f=[2*e+h for e in ev]
res=[[(0,0,0)]*n for _ in range(n)]
for i in range(n): c=ev[i]*kap[i]; res[i][i]=(0,max(c,0),max(-c,0))
for (i,l),c in LI.items(): res[i][l]=(ev[i]-ev[l],max(c,0),max(-c,0))
fl_=lambda a,b:float(F(a,b)); Lm=np.zeros((n,n)); th=2/2**tL
for (i,l),c in LI.items(): Lm[i,l]=abs(fl_(c*sg[l],kap[i]*sg[i]))
SF=2.0**TS; W1=np.array([[fl_(bd(nW,e1[i][j])<<TS,kap[i]*sg[i]) for j in range(n)] for i in range(n)]); U1=np.array([[fl_(bd(nU,eU[i][j]),tu[j]) for j in range(n)] for i in range(n)]); A=W1@U1/float(d0-bd(nD,eD))
ch=store.load(open(HERE+'chain.json','r')); PB=ch['PB']; kP=0 if at==0 else len(ch['P'])-1; 
Zv=[sum(c if (at or q%2==0) else -c for q,c in enumerate(P)) for P in ch['P'][kP]]
a_,b_=ch['PANELS'][kP]; assert (a_ if at==0 else 1-b_)==F(1,2**SH),'end point of the panel'
gm=[F(sum(sum(SI[i][j])*Zv[j] for j in range(n)),sg[i]<<PB) for i in range(n)]; gam=np.array([abs(float(x)) if abs(x)>F(1,2**200) else 0. for x in gm]); print('gamma (leading coordinates)',['%.2g'%float(x) for x in gm])
Li=sum(np.linalg.matrix_power(1.02*2**tL*Lm,q) for q in range(8)); assert not np.linalg.matrix_power(Lm,8).any()
w0=store.load(open(HERE+'weights.json','r'))[0 if at==0 else kP]; W0=np.array([float(x) for x in w0]); Sd=np.array([sum(abs(fl_(sum(SI[i][j]),sg[i]))*W0[j] for j in range(n)) for i in range(n)]); mu=k-r-p-(max(f)-min(f))/2-2*th
def obj(lg):
    w=Li@np.exp(lg); om=(A@w/w).max()/1.; V=(U1@w/W0).max(); 
    if at==0: return np.log(V)+np.log(om*(gam/w).max())
    return np.log((np.abs(w)*lead).sum())+np.log((Sd/w).max()*1.+om*(gam/w).max())
lead=np.array([1.0 if at else 0]*n)
if at:
    lead=np.array([sum(abs(fl_(UI[29][l][-ev[l]],tu[l])) for _ in (0,)) if 0<=-ev[l]<len(UI[29][l]) else 0. for l in range(n)])
random.seed(2); base=gam+1e-6*gam.max() if at==0 else Sd/Sd.max()+1e-9; lg=np.log(base); o=obj(lg); st=4.
while st>.05:
    im=False
    for i in random.sample(range(n),n):
        for s_ in (st,-st):
            l2=lg.copy(); l2[i]+=s_; o2=obj(l2)
            if o2<o-1e-9: lg,o,im=l2,o2,True
    if not im: st/=2
w=Li@np.exp(lg); sh=max(0,int(max(log2(tu[i])-log2(w[i]) for i in range(n)))+12); wt=[max(1,int(F(float(w[i]))*2**sh/tu[i])) for i in range(n)]; wn=[a*b for a,b in zip(tau,wt)]; vn=[sum(bd(nU,eU[i][j])*wt[j] for j in range(n)) for i in range(n)]
big=lambda P:min((rr//l).bit_length()-1 if l else 10**6 for l,rr in P)
assert all((sum((res[i][j][1]+res[i][j][2])*wn[j] for j in range(n) if j!=i)<<tL)<=kap[i]*wn[i] for i in range(n)),'tL'
tW=big([(sum(bd(nW,e1[i][j])*vn[j] for j in range(n)),kap[i]*wn[i]*d0) for i in range(n)]); tG=big([(sum(bd(nG,eG[i][j])*wt[j] for j in range(n)),wn[i]) for i in range(n)]); Mx=1
for x in kap: Mx=lcm(Mx,x)
Lm_=[[LI.get((i,j),0)*(Mx//kap[i]) if i!=j else 0 for j in range(n)] for i in range(n)]; sq=0; Y=fl.fmpz_mat(Lm_)
while any(x!=0 for x in Y.entries()): Y=Y*Y; sq+=1
bi=lambda cs:1+max(bl(x) for c in cs for x in (c or [0])); a=bi(c for q in SI for c in q); b=max(bi(c for q in Nc for c in q),bi([DI])); u=bi(c for q in Uc for c in q); m_=lambda c,wd:len(c)<<wd
m1=max(m_(DI,b)*(kap[i]*len(SI[i][j])*m_(SI[i][j],a)+sum((res[i][l][1]+res[i][l][2])*m_(SI[l][j],a) for l in range(n)))+kap[i]*sum(m_(SI[i][l],a)*m_(Nc[j][l],b) for l in range(n)) for i in range(n) for j in range(n)); m2=max(sum(m_(SI[i][l],a)*m_(Uc[j][l],u) for l in range(n))+tau[j] for i in range(n) for j in range(n))
wd=max(bl(m1),bl(m2))+1; wd=max(wd,max(max(map(max,t)) for t in (e1,eG,eU))+2)
lgF=lambda x:(math.log2(x.numerator)-math.log2(x.denominator)) if x>0 else -9999.
tg=1/(1-F(1,2**tG)); H=4*F(d0,2**tW)*tg/(d0-bd(nD,eD)); B=max(abs(gm[i])*sg[i]/wn[i] for i in range(n)); muF=F(k-r-p)-F(max(f)-min(f),2)-F(4,2**tL)
print('AT',at,'SH',SH,'N',N,'| mu %.2f'%float(muF),'conditions 6H<=mu',6*H<=muF,'| w %d a %d b %d u %d k %d g %d h %d tW %d tG %d tL %d nD %d eD %d kap %d bits M %d bits sq %d wt %d bits'%(wd,a,b,u,k,gg,h,tW,tG,tL,nD,eD,max(map(bl,kap)),bl(Mx),sq,max(map(bl,wt))))
er=[vn[i]*tg*6*B*H/muF for i in range(n)]
if at==0: print('error of the 30 functions at the panel, relative to the weights of panel 0: 2^%.1f; absolute max 2^%.1f'%(max(lgF(er[i]/w0[i]) for i in range(n)),max(map(lgF,er))))
nzb=lambda P:(sum(bool(c) for q in P for c in q),sum(bl(x)+1 for q in P for c in q for x in c)/1e6)
def wsz(P): cs=[c for q in P for c in q if any(c)]; L=max(map(len,cs)); W=[1+max([bl(c[t]) for c in cs if len(c)>t]+[1]) for t in range(L)]; return sum(sum(W[:len(c)]) for c in cs)/4e6
print('S, U: entries, Mbit',nzb(SI),nzb(UI),'| stored with common widths, MB of hex %.2f + %.2f'%(wsz(SI),wsz(Uc)),'%.0fs'%(time.time()-t0))
store.dump(dict(at=at,SH=SH,n=n,w=wd,a=a,b=b,u=u,p=p,r=r,k=k,g=gg,S=SI,N=Nc,U=Uc,D=DI,kap=kap,res=res,f=f,h=h,tau=tau,wt=wt,nW=nW,eW=e1,nG=nG,eG=eG,nU=nU,eU=eU,tW=tW,tG=tG,tL=tL,d=d0,nD=nD,eD=eD,M=Mx,sq=sq,vn=vn,sig=sg,tu=tu,FE=[str(x) for x in FE.coeffs()],sys=(g,cg)),open(HERE+'data_%d.json'%at,'w'))
