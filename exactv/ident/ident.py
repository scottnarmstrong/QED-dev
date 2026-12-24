"""Exact comparison, term by term: f3g.json  against  fgTerm of SetEF3gSharpDefs.  No sampling.
For each forest: core symbols; phi: the ten Lean variables (values of fgPt X) as polynomials in the core symbols; psi: the data atoms as polynomials in the core symbols.
(R) each value in phi, psi is checked as an identity of rational functions of alpha;  (N) the numerators are equal as polynomials in the core symbols and d;  (U),(E) U and exponent as rational functions of alpha."""
import json,sys,time
from lnum import *
from flint import fmpq_mpoly_ctx,Ordering,fmpq
J=json.load(open(sys.argv[1] if len(sys.argv)>1 else '../at/f3g.json')); SC=J['scale']; assert J['nu']==[1,1,1,2,3,2,2]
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
k1,k2,k3,k12,k123,k13,k23=[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,1,1],[1,0,1],[0,1,1]
row=lambda l4,l5:[k1,k2,k3,k1,l4,l5,k2,k13,k23]
LX={'1':fgLine,'A':row(k12,k3),'P':row(k2,k23),'Q':row(k1,k13),'PA':row(k2,k3),'QA':row(k1,k3)}; LX['D']=LX['AD']=LX['A']
EX={'1':fgExt,'D':fgExt,'A':[0,0,0,1,1,0,1,0,0],'P':[0,0,0,1,0,0,0,0,0],'Q':[0,0,0,0,0,0,1,0,0]}; EX['AD']=EX['A']; EX['PA']=EX['P']; EX['QA']=EX['Q']
DAMP={'1':(),'D':(),'A':(2,),'AD':(2,),'P':(1,2),'PA':(1,2),'Q':(0,2),'QA':(0,2)}; MOM={'A':(1,1,1),'PA':(0,1,0),'QA':(1,0,0),'AD':(0,0,1)}
PT={X:point(LX[X],EX[X]) for X in LX}; u=Q(A1,a[2]+a[5]); x=Q(a[5],a[2]+a[5])
def gEX(X): return PT[X][2]+Q(sum((a[i] for i in DAMP[X]),A0))
# ---------- core ring
CN=['d','r00','r01','r02','r11','r12','r22','m0','m1','m2','y','q','g','Z']; S=fmpq_mpoly_ctx.get(CN,Ordering.degrevlex); s=dict(zip(CN,S.gens())); h=fmpq(1,2); S0,S1=S.constant(0),S.constant(1); D_=s['d']
r00,r01,r02,r11,r12,r22,m0,m1,m2,y,q,g,Z=[s[k] for k in CN[1:]]
def val(P,V):
    """value of a core polynomial at rational functions"""
    t=Q(A0)
    for e,c in P.to_dict().items():
        z=Q(A.constant(c))
        for n,k in zip(CN,e):
            for _ in range(int(k)): z=z*V[n]
        t=t+z
    return t
def data(name,psi):
    r={}; an=J['atomnames']; pw={}
    def P(z,k):
        if (z,k) not in pw: pw[z,k]=psi[z]**k
        return pw[z,k]
    groups={}
    for co,m in TD[name]['num']:
        t=sum((fmpq(c)*D_**i for i,c in enumerate(co)),S0)
        for z,k in m: t=t*P(an[z],k)
        groups[len(groups)]=t
    L=list(groups.values())
    while len(L)>1: L=[L[i]+L[i+1] if i+1<len(L) else L[i] for i in range(0,len(L),2)]
    return L[0]
def comp(P,w,k): return M.from_dict({e:c for e,c in P.to_dict().items() if sum(int(e[i]) for i in w)==k})
def sub(P,phi): return P.compose(*phi,ctx=S)       # phi: ten core polynomials
def coeff(P,name,k):
    i=CN.index(name); r={}
    for e,c in P.to_dict().items():
        if e[i]==k: e=list(e); e[i]=0; r[tuple(e)]=c
    return S.from_dict(r)
def shift(X,t):
    """fgShift v e x t, x = 1 - y, Polynomial variable Z"""
    v0,v1,e=MOM[X]; xx=1-y
    return [t[0],t[1],xx*(e-v0*t[0]-v1*t[1]),t[3],t[4],-xx*(v0*t[3]+v1*t[4]),t[6],-xx*(v0*t[4]+v1*t[6]),Z+xx**2*(v0*t[3]+2*v0*v1*t[4]+v1*t[6]),t[9]]
def check(X,phi,psi,V,lean,sign,parts=None):
    """V: values of the used core symbols; phi: core polynomials for the nine Lean variables that occur; lean: dict data-term name -> (Lean numerator, Lean exponent)"""
    U,pt,_=PT[X]; ok={}
    bad=[i for i in range(9) if phi[i] is not None and not val(phi[i],V)==pt[i]]; ok['R phi']=(not bad,bad)
    bad=[z for z,p in psi.items() if not val(p,V)==AT[z]]; ok['R psi']=(not bad,bad)
    for nm,(num,ex) in lean.items():
        t=TD[nm]; used={J['atomnames'][z] for _,m in t['num'] for z,k in m}; assert used<=set(psi),used-set(psi)
        dt=data(nm,psi); ok[nm]=dict(U=JP[t['u']]==U,E=sum((Q(JP[i],A1)*Q(A1,JP[j]) for i,j in t['ex']),Q(A0))==ex,N=dt==SC*sign*num,mon_data=len(t['num']),mon_core=len(dt),mon_lean=len(num))
        if not ok[nm]['N']: print('   DIFFERENCE',nm,(lambda D:(len(D),str(D)[:300]))(dt-SC*sign*num))
    print('forest',X,'sign',sign,ok,round(time.time()-t0,1),'s',flush=True); return ok
t0=time.time(); N,DEL,ND=load(); RES={}
# ---- 1
phi=[-m0,m1,None,r00*h,-r01*h,-(r02+r00-r01)*h,r11*h,-(r12+r11-r01)*h,(r22+r00+r11-2*r01+2*r02+2*r12)*h,D_]
V={k:AT[k] for k in ('r00','r01','r02','r11','r12','r22','m0','m1','m2')}
for sg in (1,-1):
    c=1+m0-m1+sg*m2
    if val(c,V)==PT['1'][1][2]: phi[2]=c; print('s3 = 1 + m0 - m1 %s m2'%('+' if sg>0 else '-'))
psi={k:s[k] for k in V}; psi.update(u0=r00-r01,u1=r11-r01)
RES['1']=check('1',phi,psi,V,{'1':(sub(N,phi),gEX('1'))},1)
# ---- P, Q
NP,NQ=comp(N,(6,7,8),5),comp(N,(3,5,8),5); print('components: P',len(NP),'Q',len(NQ),'| heavier parts:',[(max(sum(int(e[i]) for i in w) for e in N.to_dict())) for w in ((6,7,8),(3,5,8))])
phi=[-m0,S0,S0,g,S0,S0,r11*h,-(r12+r11)*h,(r22+r11+2*r12)*h,D_]
RES['P']=check('P',phi,{'P.m0':m0,'P.r11':r11,'P.r12':r12,'P.r22':r22},dict(m0=AT['P.m0'],r11=AT['P.r11'],r12=AT['P.r12'],r22=AT['P.r22'],g=Q(A1,2*(a[0]+a[3]))),{'P':(sub(NP,phi),gEX('P'))},-1)
phi=[S0,m1,S0,r00*h,S0,-(r02+r00)*h,g,S0,(r22+r00+2*r02)*h,D_]
RES['Q']=check('Q',phi,{'Q.m1':m1,'Q.r00':r00,'Q.r02':r02,'Q.r22':r22,'Q.u0':r00},dict(m1=AT['Q.m1'],r00=AT['Q.r00'],r02=AT['Q.r02'],r22=AT['Q.r22'],g=Q(A1,2*(a[1]+a[6]))),{'Q':(sub(NQ,phi),gEX('Q'))},-1)
# ---- A, D, AD : core e00,e01,e11,f0,f1 (called r00,r01,r11,m0,m1), q, y
V=dict(r00=AT['e00'],r01=AT['e01'],r11=AT['e11'],m0=AT['f0'],m1=AT['f1'],q=AT['q'],y=AT['y']); assert val(1-y,V)==x and AT['q']==u
soft={'e00':r00,'e01':r01,'e11':r11,'f0':m0,'f1':m1,'q':q,'y':y}
base=[-m0,m1,None,r00*h,-r01*h,S0,r11*h,S0,q*h,D_]
lead=lambda P,X,t:q*coeff(sub(P,shift(X,t)),'Z',1)*h
Del=sub(DEL,[S0 if p is None else p for p in base]); assert not any(e[2] or e[5] or e[7] or e[8] for e in DEL.to_dict())
xx=1-y; ff=2+(D_**2-4)*xx*h; rho=xx*(2-xx)*(2+(D_-2)*xx); psiA=dict(soft); psiA.update({'A.r00':r00,'A.r01':r01,'A.r11':r11,'A.m0':m0,'A.m1':m1,'A.r02':-y*(r00-r01),'A.r12':-y*(r11-r01),'A.m2':y*(1+m0-m1),'A.r22':q})
LA=lead(N,'A',base); RES['A']=check('A',base,psiA,V,{'A':(LA,gEX('A')),'A:os':(Del*(q*ff+rho),gEX('D')),'A:fw':(-q*ff*Del,gEX('A'))},-1)
phi=list(base); phi[2]=xx; RES['D']=check('D',phi,soft,V,{'D':(sub(ND,phi),gEX('D'))},-1)
RES['AD']=check('AD',base,soft,V,{'AD':(lead(ND,'AD',base),gEX('AD'))},1)
# ---- PA, QA
bP=[-m0,S0,S0,g,S0,S0,r11*h,S0,q*h,D_]; V=dict(m0=AT['PA.A.m0'],r11=AT['PA.A.r11'],q=AT['q'],y=AT['y'],g=Q(A1,2*(a[0]+a[3])))
RES['PA']=check('PA',bP,{'PA.A.m0':m0,'PA.A.r11':r11,'PA.A.r22':q,'PA.A.r12':-y*r11},V,{'PA':(lead(NP,'PA',bP),gEX('PA'))},1)
bQ=[S0,m1,S0,r00*h,S0,S0,g,S0,q*h,D_]; V=dict(m1=AT['QA.A.m1'],r00=AT['QA.A.r00'],q=AT['q'],y=AT['y'],g=Q(A1,2*(a[1]+a[6])))
RES['QA']=check('QA',bQ,{'QA.A.m1':m1,'QA.A.r00':r00,'QA.A.r22':q,'QA.A.r02':-y*r00},V,{'QA':(lead(NQ,'QA',bQ),gEX('QA'))},1)
ok=all(v[0] if isinstance(v,tuple) else v['U'] and v['E'] and v['N'] for R in RES.values() for v in R.values()); names={k for R in RES.values() for k in R if not k.startswith('R ')}
print('ALL',ok,'| data terms covered',names==set(TD),len(names),'| atoms covered: all used atoms have a relation'); 
if __name__=='__main__': import resource; print('MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20,round(time.time()-t0,1),'s'); sys.exit(0 if ok else 1)
