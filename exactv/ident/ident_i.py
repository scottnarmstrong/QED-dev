"""Exact comparison, term by term: f3i.json against iTerm of SetEF3iSharpDefs (origin/he6). No sampling. Method as ident.py:
phi = the ten Lean variables at the evaluation point as polynomials in core symbols; psi = the data atoms as polynomials in core symbols.
(R) values of phi, psi are identities of rational functions of alpha; (N) numerators equal as polynomials in core symbols and d; (U),(E) as rational functions of alpha."""
import json,sys,time
from lnum_i import *
from flint import fmpq_mpoly_ctx,Ordering,fmpq
J=json.load(open(sys.argv[1] if len(sys.argv)>1 else '../at/f3i.json')); SC=J['scale']; assert J['nu']==[1,1,1,3,2,2,2]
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
row=lambda l4,l5,l6:[k1,k2,k3,k1,l4,l5,l6,k12,k13]
e_=lambda *i:[int(j in i) for j in range(9)]
BL=('one','a','b','p','pa','pb'); SGN=dict(one=1,a=-1,b=-1,p=-1,pa=1,pb=1)
LX={('one',0):iLine,('a',0):row(k12,k3,k3),('b',0):row(k2,k2,k13)}
for x in ('one','p'): LX[x,1]=row(k2,k23,k3)
for x in ('a','pa'): LX[x,1]=row(k2,k3,k3)
for x in ('b','pb'): LX[x,1]=row(k2,k2,k3)
for x in ('p','pa','pb'): LX[x,0]=LX[x,1]
EM=dict(one=iExt,p=iExt,a=e_(3,4),pa=e_(3,4),b=e_(3,6),pb=e_(3,6)); EE=dict(one=iExt,a=e_(3,4),b=e_(3,6),p=e_(3),pa=e_(3),pb=e_(3)); DAMP=dict(one=(),a=(2,),b=(1,),p=(1,2),pa=(1,2),pb=(1,2))
CN=['d','s','g','Y2','Y3','q22','q23','q33','s2','s3','q12','q13']; S=fmpq_mpoly_ctx.get(CN,Ordering.degrevlex); Sg=dict(zip(CN,S.gens())); h=fmpq(1,2); S0,S1=S.constant(0),S.constant(1); D_=Sg['d']
def val(P,V):
    t=Q(A0)
    for e,c in P.to_dict().items():
        z=Q(A.constant(c))
        for n,k in zip(CN,e):
            for _ in range(int(k)): z=z*V[n]
        t=t+z
    return t
def data(name,psi):
    an=J['atomnames']; pw={}; L=[]
    def P(z,k):
        if (z,k) not in pw: pw[z,k]=psi[z]**k
        return pw[z,k]
    for co,m in TD[name]['num']:
        t=sum((fmpq(c)*D_**i for i,c in enumerate(co)),S0)
        for z,k in m: t=t*P(an[z],k)
        L.append(t)
    while len(L)>1: L=[L[i]+L[i+1] if i+1<len(L) else L[i] for i in range(0,len(L),2)]
    return L[0]
def comp(P,w,k): return M.from_dict({e:c for e,c in P.to_dict().items() if sum(int(e[i]) for i in w)==k})
sub=lambda P,phi: P.compose(*phi,ctx=S)
s,g,Y2,Y3,q22,q23,q33,s2,s3,q12,q13=[Sg[n] for n in CN[1:]]
t0=time.time(); N=load_i(); NP=comp(N,(6,7,8),4)
TOP=dict(one=N,a=comp(N,(8,),3),b=comp(N,(6,),3),p=NP,pa=comp(NP,(8,),3),pb=comp(NP,(6,),3)); print('tops',{k:(len(v),len({e[:9] for e in v.to_dict()})) for k,v in TOP.items()})
# atoms of each term as polynomials in the core symbols
Pat=dict(t27=g,t28=s); BA=dict(t31=q22,t32=-q23,t33=q33,t52=Y2,t53=Y3)
PSI={('one',0):dict(t0=g,t1=-q12,t2=-q13,t3=q22,t4=-q23,t5=q33,t6=s,t7=s2,t8=s3),
 ('p',0):dict(Pat,t29=Y2*g,t30=Y3*g,t31=q22,t32=-q23,t33=q33,t34=Y2*(1-s),t35=Y3*(1-s)),
 ('a',0):dict(t9=g,t10=s,t11=-q12,t13=q22,t15=q33,t16=s2),('b',0):dict(t18=g,t19=s,t21=-q13,t22=q22,t24=q33,t26=s3),
 ('pa',0):dict(Pat,t15=q33,t36=q22,t39=Y2*g,t40=Y2*(1-s)),('pb',0):dict(Pat,t22=q22,t42=q33,t43=Y3*g,t47=Y3*(1-s)),
 ('one',1):dict(Pat,**BA),('p',1):dict(Pat,**BA),('a',1):dict(Pat,t15=q33,t36=q22,t55=Y2),('pa',1):dict(Pat,t15=q33,t36=q22,t55=Y2),
 ('b',1):dict(Pat,t22=q22,t42=q33,t57=Y3),('pb',1):dict(Pat,t22=q22,t42=q33,t57=Y3)}
NAME=dict(one='',a='A',b='B',p='P',pa='PA',pb='PB'); RES={}
for c in (0,1):
    for x in BL:
        nm=(NAME[x]+('C' if c else '')) or '1'; U,pt,_=point(LX[x,c],EM[x]); U2,_,F=point(LX[x,c],EE[x]); assert U==U2
        ex=F+Q(sum((a[i] for i in DAMP[x]),A0)); two=Q(A.constant(2)); useY=c or x in ('p','pa','pb')
        V=dict(s=pt[0],g=two*pt[3],q22=two*pt[6],q23=two*pt[7],q33=two*pt[8],q12=two*pt[4],q13=two*pt[5],s2=pt[1],s3=pt[2],Y2=pt[1],Y3=pt[2])
        # Lean point (iPt) in core symbols; symbols that vanish as rational functions are set to zero (checked)
        z=lambda n,p: S0 if V[n]==0 else p
        pp=[s,z('Y2',Y2) if useY else z('s2',s2),z('Y3',Y3) if useY else z('s3',s3),g*h,z('q12',q12*h),z('q13',q13*h),q22*h,z('q23',q23*h),q33*h,D_]
        phi=pp if not useY else [s,pp[1]*(1-s),pp[2]*(1-s),pp[3],-pp[1]*pp[3],-pp[2]*pp[3]]+pp[6:]
        rphi=all(val(p,V)==v for p,v in zip(pp,pt)); T_=TOP[x]
        if c:
            sp=[S0,pp[1],pp[2],S0,S0,S0]+pp[6:]; num=(2*s-s**2+D_*g*h)*h*(sub(T_.derivative(0),sp)-pp[1]*sub(T_.derivative(1),sp)-pp[2]*sub(T_.derivative(2),sp))
        else: num=sub(T_,phi)
        psi=PSI[x,c]; bad=[n for n,p in psi.items() if not val(p,V)==AT[n]]; t=TD[nm]; used={J['atomnames'][i] for _,m in t['num'] for i,k in m}; assert used<=set(psi),used-set(psi)
        sg=SGN[x]*(-1 if c else 1); dt=data(nm,psi); r=dict(Rphi=rphi,Rpsi=not bad,U=JP[t['u']]==U,E=sum((Q(JP[i],A1)*Q(A1,JP[j]) for i,j in t['ex']),Q(A0))==ex,N=dt==SC*sg*num)
        RES[nm]=r; print('term %-4s sign %+d'%(nm,sg),r,'| data monomials',len(t['num']),'core terms',len(dt),len(num),'core symbols',[n for n,k in zip(CN,num.degrees()) if k],'deg d',max(int(e[0]) for e in num.to_dict()),bad or '',round(time.time()-t0,1),'s',flush=True)
ok=all(all(r.values()) for r in RES.values()) and set(RES)==set(TD) and len(TD)==len(J['terms']); used={J['atomnames'][i] for t in J['terms'] for _,m in t['num'] for i,k in m}
print('ALL',ok,'| terms',len(RES),'| atoms used',len(used),'of',len(J['atomnames']))
if __name__=='__main__': import resource; print('MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20,round(time.time()-t0,1),'s'); sys.exit(0 if ok else 1)
