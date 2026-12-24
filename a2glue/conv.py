"""(R) absolute convergence of EVERY forest term with regulators (d=4: factor a/(1+a) * exp(-lam^2 a) per photon) and
(Q) of every forest term with min(a,1/a)^s per photon, |Re d-4|<=0.4.  (DR1) bare two-loop: no ray with tau_U=0 and order<=0.
Checked monomial by monomial on the complete ray list."""
from polys_b import *; from afan import *
import pickle
def run(n,polys,exps,terms,phot,label):
    A1=[tuple(sorted([(0,)*n,tuple(int(i==q) for i in range(n))])) for q in phot]; e=[(tuple([tuple(int(i==q) for i in range(n))]),()) for q in phot]
    F=Fan(n,polys+A1,exps+e,False); N=40
    for mode in ('none','R','Q'):
        worst=(9,)
        for nm,mu,pw,ex in terms:
            mu=list(mu); pf=lambda p:pw(p)
            for p in ((2,) if mode!='Q' else (1.8,2.2)):
                pp=list(pw(p)); m=list(mu); xx=list(ex)
                if mode=='R':
                    for q,a in zip(phot,A1): m[q]+=1; pp.append((a,-1))
                    xx+=e
                if mode=='Q':
                    for q,a in zip(phot,A1): m[q]+=5; pp.append((a,-10))
                k=F.kap(tuple(m),pp,xx,N); worst=min(worst,(k[0],nm))
        print(label,mode,'rays',len(F.R),'terms',len(terms),'min kappa',worst,flush=True)
    return F
# --- f2b: a,e,b,f
v=lambda *i:tuple(sorted(tuple(int(j==k) for j in range(4)) for k in i)); a,e,b,f=range(4)
T=v(a,e); Sg=v(b,f); Fd=pa(pm(v(f),T),pm(v(a),v(e))); Ub=pa(pm(Sg,T),pm(v(a),v(e))); eT=(v(e),(T,)); eA=(v(a),()); fS=(v(f),(Sg,)); fD=(Fd,(T,Ub))
H=defaultdict(dict)
for k,c in table2b().items(): H[k[:2]][k[2:]]=c
P={k:ry(t) for k,t in H.items()}; I=ry(table1(['a0',3,'m',3,'a0'],(1,3))); D3=ry({(0,1):Rd(1)}); t=[]; bare=[]
for (n,m),Pc in P.items():
    for (k,l) in Pc:
        q=((0,1+m,0,2),(lambda p,n=n,m=m,k=k,l=l:[(Ub,-p-k-l),(T,k-n-m),(Fd,l)]),[eT,fD]); t.append(('X',)+q); bare.append(q)
        if n==1: t.append(('A',(0,1+m,0,2+l),lambda p,m=m,k=k,l=l:[(T,-p-1-m),(Sg,-p-k-l)],[eA,fS]))
for (k,l) in I:
    for n,m,ex in ((0,1,eT),(1,0,eT),(1,1,eT),(1,0,eA),(1,1,eA)): t.append(('row',(0,1+m,0,2+l),lambda p,n=n,m=m,k=k,l=l:[(T,-p-n-m),(Sg,-p-k-l)],[ex,fS]))
for (k,l) in D3:
    for n,m,ex in ((0,1,eT),(1,0,eT),(1,1,eT),(1,0,eA),(1,1,eA)): t.append(('D,DA',(0,1+m,0,2+l),lambda p,n=n,m=m,k=k,l=l:[(T,-p-n-m),(Sg,-p-k-l)],[ex,fS]))
for l in (1,2):   # F11 pieces x F
    for n,m,ex in ((0,0,eT),(0,1,eT),(1,0,eT),(1,0,eA)): t.append(('F11,V,S1 x F',(0,1+m,0,1+l),lambda p,n=n,m=m,l=l:[(T,-p-n-m),(Sg,-p-l)],[ex,fS]))
Fb=run(4,[T,Sg,Fd,Ub],[eT,eA,fS,fD],t,(a,b),'f2b+products')
def dr1(F,U,bare,exps,label,n,phot):
    R=F.R; tu=F.tau(U); ok=np.ones(len(R),bool)
    for A,B in exps: ok&=(2*F.tau(A)>=sum(F.tau(x) for x in B))
    m=np.min([R@(np.array(mu)+1)+sum(k*F.tau(Q) for Q,k in pw(2)) for mu,pw,ex in bare],axis=0)
    z=ok&(tu==0); print(label,'rays with bounded exponent',ok.sum(),'; tau_U=0:',z.sum(),'min order there',m[z].min(),'; critical rays',(ok&(m<=0)).sum(),'mixed-sign critical',sum(1 for r in R[ok&(m<=0)] if min(r[list(phot)])<0<max(r[list(phot)])), 'min |2/tau_U|',2/np.abs(tu[ok&(m<=0)]/np.gcd.reduce(R[ok&(m<=0)],axis=1)).max())
    for r,q in zip(R[z],m[z]): print('    tau_U=0 ray',r.tolist(),'order',q)
dr1(Fb,Ub,bare,[eT,fD],'DR1 f2b',4,(a,b))
# --- f2a
n=5; a0,a1,e3,e4,e5=range(5); v=lambda *i:tuple(sorted(tuple(int(j==k) for j in range(n)) for k in i))
s=v(a0,e3); tA=v(a1,e4,e5); sp=v(a1,e5); tB=v(a0,e3,e4); g=v(e4,e5); gp=v(e3,e4); U=pa(pm(tA,s),pm(v(e4),sp)); Y0=pa(pm(v(e3),tA),pm(v(e4),v(a1))); Y1=pa(pm(v(e5),tB),pm(v(e4),v(a0)))
xs=(v(e3),(s,)); xg=(g,(tA,)); xsp=(v(e5),(sp,)); xgp=(gp,(tB,)); xa=(v(a1),()); ALL=[xs,xg,xsp,xgp]
G=pickle.load(open('G2a.pkl','rb')); t=[]; bare=[]
for (k0,k1,k2,l0,l1) in G:
    q=((0,0,1,1+k1,1),(lambda p,k0=k0,k1=k1,k2=k2,l0=l0,l1=l1:[(U,-p-k0-k1-k2-l0-l1),(tA,k0),(tB,k2),(Y0,l0),(Y1,l1)]),ALL); t.append(('X',)+q); bare.append(q)
for l in (1,2): t.append(('A',(0,0,1+l,1,1),lambda p,l=l:[(s,-p-l),(tA,-p-3)],[xs,xa]))
Fa=run(5,[s,tA,sp,tB,U,Y0,Y1],ALL+[xa],t,(a0,a1),'f2a'); dr1(Fa,U,bare,ALL,'DR1 f2a',5,(a0,a1))
