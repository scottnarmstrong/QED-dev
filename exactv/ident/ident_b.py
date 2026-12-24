"""Exact comparison, term by term: f3b.json against bTerm of SetEF3bSharpDefs (origin/he6). No sampling.
Core symbols = the eight block variables of Lean's bPt: z,w,p,q,y,u,x,d. bCoreNum is transcribed literally (bPsi, bOpP, bOpB, bOpA, bOpE, bOpD, bScale, bIns).
(R) each data atom = a polynomial in the block variables, checked as rational functions of alpha at bPt S a; (N) numerators equal as polynomials; (U),(E) as rational functions of alpha."""
import json,sys,time
from lnum_b import *
from flint import fmpq_mpoly_ctx,Ordering,fmpq
J=json.load(open(sys.argv[1] if len(sys.argv)>1 else '../at/f3b.json')); SC=J['scale']; assert J['nu']==[1,1,1,2,2,3,2]
A=fmpq_mpoly_ctx.get(['a%d'%i for i in range(7)],Ordering.degrevlex); a=A.gens(); A0,A1=A.constant(0),A.constant(1)
# ---------- rational functions of alpha: pairs (num, den), compared by cross multiplication
class Q:
    def __init__(s,n,m=None): s.n=n if not isinstance(n,(int,type(fmpq(1)))) else A.constant(n); s.m=A1 if m is None else m
    def co(s,o): return o if isinstance(o,Q) else Q(o)
    def __add__(s,o): o=s.co(o); return Q(s.n+o.n,s.m) if s.m==o.m else Q(s.n*o.m+o.n*s.m,s.m*o.m)
    __radd__=__add__
    def __neg__(s): return Q(-s.n,s.m)
    def __sub__(s,o): return s+(-s.co(o))
    def __mul__(s,o): o=s.co(o); return Q(s.n*o.n,s.m*o.m)
    __rmul__=__mul__
    def __eq__(s,o): o=s.co(o); return s.n*o.m==o.n*s.m
pol=lambda p:A.from_dict({tuple(e):fmpq(c) for e,c in p})
JP=[pol(p) for p in J['P']]; AT={n:Q(pol(x[0]),JP[x[1]]) for n,x in zip(J['atomnames'],J['atoms'])}; TD={t['name']:t for t in J['terms']}
# ---------- Lean point: gMat, gVec, det, adjugate for lines L, ext e, padding 0 on 7, 8
def adj3(m): c=lambda i,j:m[(i+1)%3][(j+1)%3]*m[(i+2)%3][(j+2)%3]-m[(i+1)%3][(j+2)%3]*m[(i+2)%3][(j+1)%3]; return [[c(j,i) for j in range(3)] for i in range(3)]
def point(L,e):
    m=[[sum((L[i][r]*L[i][s]*a[i] for i in range(7)),A0) for s in range(3)] for r in range(3)]; v=[sum((e[i]*L[i][r]*a[i] for i in range(7)),A0) for r in range(3)]
    ad=adj3(m); U=sum((m[0][j]*ad[j][0] for j in range(3)),A0); w=[sum((ad[j][k]*v[k] for k in range(3)),A0) for j in range(3)]
    return U,[Q(x,U) for x in w]+[Q(ad[j][k],2*U) for j,k in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))],Q(sum((v[j]*w[j] for j in range(3)),A0),U)

CN=['z','w','p','q','y','u','x','d']; S_=fmpq_mpoly_ctx.get(CN,Ordering.degrevlex); G=S_.gens(); z,w,p,q,y,u,x,D_=G; S0,S1=S_.constant(0),S_.constant(1); h=fmpq(1,2)
def val(P,V):
    t=Q(A0)
    for e,c in P.to_dict().items():
        v=Q(A.constant(c))
        for n,k in zip(CN,e):
            for _ in range(int(k)): v=v*V[n]
        t=t+v
    return t
def data(name,psi):
    an=J['atomnames']; pw={}; L=[]
    def P(a,k):
        if (a,k) not in pw: pw[a,k]=psi[a]**k
        return pw[a,k]
    for co,m in TD[name]['num']:
        t=sum((fmpq(c)*D_**i for i,c in enumerate(co)),S0)
        for a,k in m: t=t*P(an[a],k)
        L.append(t)
    while len(L)>1: L=[L[i]+L[i+1] if i+1<len(L) else L[i] for i in range(0,len(L),2)]
    return L[0]
# ---------- Lean: operations on numerators
PSI=[q-y*z,z,x*(1-z),p+y**2*w,-(y*w),y*x*w,w,-(x*w),u+x**2*w,D_]
Blk=lambda P:P.compose(*PSI,ctx=S_)
def part(P,ix,k): return P.context().from_dict({e:c for e,c in P.to_dict().items() if sum(int(e[i]) for i in ix)==k})
opP=lambda P:part(P,(6,7,8),5); opB=lambda P:part(P,(2,),3); opA=lambda P:part(P,(5,),1)
opE=lambda P:P.derivative(0).compose(S0,S0,p,q,y,u,x,D_,ctx=S_)*(2*z-z**2+D_*w)
t0=time.time(); N,DEL,E345=load_b(); BE345=Blk(E345)
opD=lambda P:P.derivative(0).derivative(3).derivative(3).compose(S0,S0,S0,S0,S0,u,x,D_,ctx=S_)*BE345
CORES=('one','p','b','d','e','be','de')
def core(P):
    b=Blk(P); B=opB(b); D=opD(b); return dict(one=b,p=Blk(opP(P)),b=B,d=D,e=opE(b),be=opE(B),de=opE(D))
CO=core(N); CD=core(DEL); INS={S:(S0 if S in ('p','d','de') else CD[S]) for S in CORES}; SCL=dict(one=1,p=1,b=1,d=fmpq(1,16),e=h,be=h,de=fmpq(1,32))
# ---------- Lean: block parameters
al=[Q(t) for t in a]; inv=lambda f:Q(f.m,f.n); c_=lambda k:Q(A.constant(k)); V_=al[2]+al[6]; X_=al[6]*inv(V_)
def bpt(S,b):
    tau=S in ('one','p','d'); rho=(not b) and S in ('one','p','b'); own=al[2]*al[6]*inv(V_) if rho else c_(0)
    if S=='p': W=al[0]+al[3]; q_=al[3]*inv(W); y_=c_(0); T=al[1]+al[4]+al[5]+own; z_=c_(0)
    else:
        W=al[0]+al[3]+al[4]; q_=(al[3]+al[4])*inv(W); y_=al[4]*inv(W); T=al[1]+al[5]+own; n=al[5]+own
        if tau: T=T+al[4]*(al[0]+al[3])*inv(W); n=n+al[4]*al[0]*inv(W)
        z_=n*inv(T)
    EO={'p':lambda:al[1]+W*q_*q_,'b':lambda:al[0]+T*z_*z_,'be':lambda:al[0]+T*z_*z_}.get(S,lambda:W*q_*q_+T*z_*z_)()
    return dict(z=z_,w=inv(c_(2)*T),p=inv(c_(2)*W),q=q_,y=y_,u=inv(c_(2)*V_),x=X_),V_*W*T,EO
EA=V_*X_*X_
# ---------- data atoms in block variables, by forest
xb=1-x; soft={'t14':xb,'t15':2*u}
two=dict(t9=2*(p+y**2*w),t10=2*y*w,t11=2*w,t12=q-y*z,t13=z)
one_=dict(t25=2*p,t41=2*w,t42=z,t55=q)
AP={('one',0):dict(t0=2*(p+y**2*w),t1=2*y*w,t2=2*xb*y*w,t3=2*w,t4=2*xb*w,t5=2*(u+xb**2*w),t6=q-y*z,t7=z,t8=xb*(1-z)),
 ('one',1):dict(two,t34=2*xb*w,t35=2*xb*y*w,t36=xb*(1-z),**soft),
 ('p',0):dict(t17=2*w,t18=2*xb*w,t19=2*(u+xb**2*w),t20=q),('p',1):dict(t37=2*w,t38=2*xb*w,t20=q,**soft),
 ('b',0):dict(t25=2*p,t26=2*w,t27=2*xb*w,t28=2*(u+xb**2*w),t31=z,t33=xb*(1-z)),('b',1):dict(one_,t43=2*xb*w,t44=xb*(1-z),**soft),
 ('d',0):dict(two,**soft),('d',1):dict(two,**soft)}
for S in ('e','be','de'): AP[S,0]=AP[S,1]=dict(one_,**soft)
NM=dict(one='',p='P',b='B',d='D',e='E',be='BE',de='DE'); AN=dict(one='A',p='PA',b='BA',d='AD',e='AE',be='ABE',de='ADE'); SG=dict(one=1,p=-1,b=-1,d=-1,e=-1,be=1,de=1)
f_=2+(D_**2-4)*x*h; R_=x*(2-x)*(2+(D_-2)*x); shF=f_*2*u; RES={}; seen=set()
def go(nm,num,ex,sg,S,b):
    if num==0: RES[nm]=None; print('term %-6s Lean numerator is identically 0; in the data: %s'%(nm,nm in TD)); assert nm not in TD; return
    t=TD[nm]; V,U,EO=bpt(S,b); psi=AP[S,b]; used={J['atomnames'][i] for _,m in t['num'] for i,k in m}; assert used<=set(psi),used-set(psi); seen.update(used)
    zero=[i for i,n in enumerate(CN) if n!='d' and V[n]==0]; dt=data(nm,psi)
    if zero: num=num.compose(*[S0 if i in zero else g for i,g in enumerate(G)],ctx=S_)   # block variables that vanish at bPt S b as rational functions
    bad=[n for n in used if not val(psi[n],V)==AT[n]]
    r=dict(R=not bad,U=Q(JP[t['u']])==U,E=sum((Q(JP[i],JP[j]) for i,j in t['ex']),Q(A0))==EO+ex,N=dt==SC*sg*SCL[S]*num); RES[nm]=r
    print('term %-6s sign %+d scale %s'%(nm,sg,SCL[S]),r,'| data monomials',len(t['num']),'integers',sum(sum(1 for c in m[0] if c!=0) for m in t['num']),'block terms',len(num),'deg d',max(int(e[7]) for e in num.to_dict()),('set to 0: '+','.join(CN[i] for i in zero)) if zero else '',bad or '',round(time.time()-t0,1),'s',flush=True)
for S in CORES:
    go(NM[S] or '1',CO[S],al[2] if S=='p' else EA,SG[S],S,0)
    go(AN[S],opA(CO[S]),al[2],-SG[S],S,1); go(AN[S]+':os',INS[S]*(shF+R_),EA,-SG[S],S,1); go(AN[S]+':fw',-INS[S]*shF,al[2],-SG[S],S,1)
got={k for k,v in RES.items() if v}; ok=all(all(v.values()) for v in RES.values() if v) and got==set(TD) and len(TD)==len(J['terms'])
print('ALL',ok,'| terms',len(got),'of',len(TD),'| atoms used',len(seen),'of',len(J['atomnames']))
if __name__=='__main__': import resource; print('MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20,round(time.time()-t0,1),'s'); sys.exit(0 if ok else 1)
