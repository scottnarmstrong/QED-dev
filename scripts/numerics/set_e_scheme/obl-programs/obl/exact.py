"""O2-O6, O12 of H3-v4.md as identities of polynomials in Z[d, means, covariances]: d is a variable, nothing modulo a prime, no evaluation points.
Input: the Lean tables target + completion of each family, read from the checkout QED_ROOT, and own two-loop traces (num2l.py).  Module; the checks are in b.py, g.py, h.py, i.py, j.py, two.py, delta.py, soft_all.py."""
import os,sys,re,glob,itertools
W=os.path.dirname(os.path.abspath(__file__))
if 'QED_ROOT' not in os.environ: sys.exit('set QED_ROOT to a checkout of QED-dev')
R_=os.environ['QED_ROOT']=os.path.abspath(os.environ['QED_ROOT']); sys.path[:0]=[W]
import num2l
from flint import fmpq_mpoly_ctx,fmpq as Q,Ordering
import common as Cm; os.chdir(W)
C=fmpq_mpoly_ctx.get(['s1','s2','s3','c11','c12','c13','c22','c23','c33','d'],Ordering.lex); X=C.gens()
B=fmpq_mpoly_ctx.get(['a','b','A','M','B','q','y','x','r','w','u','d'],Ordering.lex); a,b,AA,MM,BB,q,y,x,r,w,u,d=B.gens(); O=B.constant(0); I=B.constant(1)
IX=[[3,4,5],[4,6,7],[5,7,8]]; sm=lambda it,z:sum(it,z)
def mean(L,e,nu,TT,sign=True):
    """Gaussian mean of sum c_t prod D_i^(nu_i-t_i); D_i=l_i^2-2 e_i l_i.p, p^2=-1; signs (-1)^(sum t) for the certificate tables"""
    z=C.constant(0); n9=len(L)
    LS=[sm((L[i][j]*X[j] for j in range(3)),z) for i in range(n9)]; LC=[[sm((L[i][k]*X[IX[j][k]] for k in range(3)),z) for j in range(3)] for i in range(n9)]
    Mu=[X[9]*sm((L[i][j]*LC[i][j] for j in range(3)),z)-LS[i]**2+2*e[i]*LS[i] for i in range(n9)]
    def der(i):
        l=LC[i]; k=C.constant(e[i])-LS[i]; return [2*l[0]*k,2*l[1]*k,2*l[2]*k,-2*l[0]*l[0],-2*l[0]*l[1],-2*l[0]*l[2],-2*l[1]*l[1],-2*l[1]*l[2],-2*l[2]*l[2]]
    De=[der(i) for i in range(n9)]; op=lambda i,P:Mu[i]*P-sm((De[i][v]*P.derivative(v) for v in range(9)),z)
    lab={}
    for t,c in TT:
        k=tuple(n-j for n,j in zip(nu,t)); assert min(k)>=0,(t,nu); sg=1 if not sign or sum(t)%2==0 else -1; p=lab.get(k,z)
        lab[k]=p+sg*sm((Q(v)*X[9]**n for n,v in enumerate(c) if v),z)
    def rec(i,Z):
        if i==n9: return sm((c for _,c in Z),z)
        o=z
        for n in range(max(k[i] for k,_ in Z),-1,-1):
            o=op(i,o); G=[t for t in Z if t[0][i]==n]
            if G: o+=rec(i+1,G)
        return o
    return rec(0,list(lab.items()))
def lean(l):
    for fn in glob.glob(R_+'/'+Cm.D+'SetETraceCompletion*.lean'):
        t=open(fn).read(); m=re.search(rf'def f3{l}ScalelessCompletion : LinComb :=',t)
        if m:
            i=t.index('[',m.end()); k=0
            for j in range(i,len(t)):
                k+=(t[j]=='[')-(t[j]==']')
                if k==0: break
            return Cm.lit(t[i:j+1])
def geom(f): _,_,V,_=Cm.kin('abcdefghij'.index(f)); return [list(map(lambda z:z,v[:3])) for v in V],[v[3] for v in V]
def fam(f,nu):
    L,e=geom(f); L=[[-z for z in l] if e[i] else l for i,l in enumerate(L)]      # electron lines l_i - p, l_i = + sum of the photons
    T=[(tuple(t)+(0,)*(9-len(t)),c) for l in (Cm.D2(Cm.target(f)),Cm.D2(lean(f))) for t,c in l.items()]; return L,e,mean(L,e,nu,T)
# --- two-loop graphs from own traces: lines k1^2,k2^2 and '3','4','5'; loops (i,j) of the parent; line powers nu
def two(base,kind,loops,nu,only=None):
    num2l.CH['tmp']=(base,2); o=num2l.numer('tmp',kind); i,j=loops; un=lambda *k:[sum(z==m for z in k) for m in range(3)]
    L=[un(i),un(j),un(i),un(i,j),un(j)]; e=[0,0,1,1,1]; T={}
    for n,v in o.items():
        for m,c in v.to_dict().items():
            t=tuple(n[k]-int(m[k+1]) for k in range(5)); l=T.setdefault(t,[Q(0)]*16); l[int(m[0])]+=c
    return mean(L,e,nu,[(t,c) for t,c in T.items()],sign=False)
# --- block variables. soft loops with means a,b, covariances A,M,B; hard loops in a chain: k = kappa + sum resp*(earlier loop) + noise(var)
def chain(soft,hard):
    s={};c={}
    for l,(m,) in zip(soft,((a,),(b,))): s[l]=m
    if len(soft)>=1: c[soft[0],soft[0]]=AA
    if len(soft)==2: c[soft[1],soft[1]]=BB; c[soft[0],soft[1]]=c[soft[1],soft[0]]=MM
    done=list(soft)
    for l,kap,resp,var in hard:
        s[l]=kap+sm((resp.get(j,O)*s[j] for j in done),O)
        for j in done: c[l,j]=c[j,l]=sm((resp.get(k,O)*c[k,j] for k in done),O)
        c[l,l]=var+sm((resp.get(j,O)*c[l,j] for j in done),O); done.append(l)
    im=[s.get(k,O) for k in range(3)]+[c.get((i,j),O) for i,j in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))]+[d]
    return lambda P:P.compose(*im,ctx=B)
SW=(1,1,2,2,2,0,0,0,0,0,0,0)
wt=lambda P,W_:sorted({sum(i*j for i,j in zip(map(int,e),W_)) for e in P.to_dict()})
part=lambda P,W_,n:B.from_dict({e:c for e,c in P.to_dict().items() if sum(i*j for i,j in zip(map(int,e),W_))==n})
def top(P,vs):
    W_=[int(B.gens()[i] in vs) for i in range(12)]; n=max(wt(P,W_)); return part(P,W_,n),n
def prop(N,L):
    """N = c*L with c free of the soft variables?  c (or None)"""
    if N==0: return O
    e0,l0=next(iter(sorted(L.to_dict().items(),key=lambda z:tuple(map(int,z[0]))))); s0=tuple(map(int,e0))[:5]
    assert all(v==0 for v in tuple(map(int,e0))[5:])
    c=B.from_dict({(0,)*5+tuple(map(int,e))[5:]:v/l0 for e,v in N.to_dict().items() if tuple(map(int,e))[:5]==s0}); return c if c*L==N else None
def say(t,v): print(f'  {t}: {v}',flush=True)
def letter(name,N,L,ws):
    lo=part(N,SW,0) if N!=0 else O; m=wt(N,SW)[:1] if N!=0 else ['zero']; le=part(N,SW,ws); la=part(L,SW,ws)
    assert min(wt(L,SW))==ws; c=prop(le,la); ok=(N==0 or m[0]>=ws) and c is not None
    say(name,f'lowest soft weight {m[0]}, critical {ws}; leading part = c*lead(label), c free of the soft variables: {ok}'+(' (c = 0)' if c==0 else f' ({len(c)} terms in c, {len(le)} in the identity)' if c is not None else '')); return c
def row(name,N1,Dl,G,xs=x):
    """O2: mass row of N1 = u-coefficient (affine in x): M/2 = kappa (Delta - cG).  Here u = 1/(2V), so M is half of ((d+2)c0+4c1)/((d+2)(d-1)) of the u-coefficient"""
    i=[k for k in range(12) if B.gens()[k]==xs][0]; un=tuple(int(k==i) for k in range(12)); assert max(wt(N1,un))<=1; c0=part(N1,un,0); c1=B.from_dict({tuple(int(z)-(k==i) for k,z in enumerate(e)):c for e,c in part(N1,un,1).to_dict().items()})
    Mn=Q(1,2)*((d+2)*c0+4*c1); t=lambda k,m:4*(d-1)*Mn==2*(d+2)*(d-1)*(k*4*(d-1)*Dl-m*(d-2)**2*G); K_=(1,-1,2,-2,Q(1,2),-Q(1,2),4,-4,Q(1,4),-Q(1,4)); say(name,'M/2 = k Delta - m c G holds for (k,m) = '+str([(str(k),str(m)) for k in K_ for m in K_ if t(k,m)])+f' among {len(K_)**2} pairs tried; terms: row '+str(len(N1))+', Delta '+str(len(Dl))+', G '+str(len(G)))
du=lambda P:P.derivative(10)
def hardF(name,c,k=16):
    """O4: the coefficient c(u,x) of a D letter against k * (one-loop F2 numerator), both on one electron line of power 2: equal up to
    d/dalpha[alpha^2 V^(-d/2) e^(-V x^2) u q] / (alpha V^(-d/2) e^(-V x^2)) = u q [2 - (d/2+1) x] - x^2 (2-x) q/2,  q free of alpha"""
    num2l.CH['tmp1']=(['x','3','x'],1); o=num2l.numer('tmp1','p'); T={}
    for n,v in o.items():
        for m,cc in v.to_dict().items(): t=(n[0]-int(m[1]),n[2]-int(m[3])); l=T.setdefault(t,[Q(0)]*16); l[int(m[0])]+=cc
    F=chain([],[(0,x,{},u)])(mean([[1,0,0],[1,0,0]],[0,1],(1,2),[(t,cc) for t,cc in T.items() if any(cc)],sign=False))
    q0=-256*(d-1)*(d-2)**2; say(name,f'c = {k} F + total derivative with q = -256(d-1)(d-2)^2: {c-k*F==u*q0*(2-(d*Q(1,2)+1)*x)-x**2*(2-x)*q0*Q(1,2)}'); say('   control with -F',c+k*F==u*q0*(2-(d*Q(1,2)+1)*x)-x**2*(2-x)*q0*Q(1,2))
def ld(L,e,nus): return mean(L,e,nus,[((0,)*len(L),[1])],sign=False)
UN=lambda *i:[int(k in i) for k in range(9)]
