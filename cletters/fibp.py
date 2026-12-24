# C value of f3i (f2a) / f3j (f2b) AT FIXED PHOTON PARAMETERS, exactly:
# fixed (a1,a2) for all a  <=>  (Laplace in a_i) photon factor K_E e^{-a K_E} -> K/(K-mu_i): massive photons, mu_1, mu_2 symbolic.
# Own IBP (structure of drsplit/ctsym.py), field Q(d,mu1,mu2); first pass mod p for the equation choice.
import sys,itertools,random,time,pickle
from fractions import Fraction as Fr
import sympy
from sympy import ZZ
from sympy.polys.fields import field
from math import comb
fam=sys.argv[1]; KF,D,U1,U2=field('d,u1,u2',ZZ)
PR=(1<<61)-1; rg=random.Random(7); V0=[rg.randrange(PR) for _ in range(3)]
H=Fr(1,2)
# lines (loop coefficients, P coefficient, mass index: 'u1','u2', 1 (electron, on shell), 0 massless)
if fam=='i': FAM=[((1,0),0,'u1'),((0,1),0,'u2'),((-1,0),1,1),((0,-1),1,1),((-1,-1),1,1)]; perm=[0,1,2,4,3]
else:        FAM=[((1,0),0,'u1'),((0,1),0,'u2'),((-1,0),1,1),((-1,-1),1,1),((1,1),0,0)]; perm=[0,1,2,3,4]
# scalar products: dict index->Fr, plus 'c': (const, u1, u2)
def C_(a=0,b=0,c=0): return ('c',(Fr(a),Fr(b),Fr(c)))
if fam=='i':
    SP={(0,0):({0:Fr(1)},(0,1,0)),(1,1):({1:Fr(1)},(0,0,1)),('P',0):({0:H,2:-H},(0,H,0)),('P',1):({1:H,3:-H},(0,0,H)),(0,1):({4:H,2:-H,3:-H},(0,0,0))}
else:
    SP={(0,0):({0:Fr(1)},(0,1,0)),(1,1):({1:Fr(1)},(0,0,1)),('P',0):({0:H,2:-H},(0,H,0)),('P',1):({4:H,3:-H,0:-H,2:H},(0,-H,0)),(0,1):({4:H,0:-H,1:-H},(0,-H,-H))}
def chk():
    r=random.Random(); v=[[r.randrange(-9,9) for _ in range(6)] for _ in range(2)]; P=[1,0,0,0,0,0]; mu=[r.randrange(1,9),r.randrange(1,9)]
    dot=lambda a,b:a[0]*b[0]-sum(x*y for x,y in zip(a[1:],b[1:]))
    A=[]
    for (c,p,m) in FAM:
        q=[c[0]*a+c[1]*b+p*z for a,b,z in zip(v[0],v[1],P)]; A.append(dot(q,q)-(mu[0] if m=='u1' else mu[1] if m=='u2' else m))
    for k,(l,cc) in SP.items():
        a=P if k[0]=='P' else v[k[0]]; assert dot(a,v[k[1]])==sum(c*A[j] for j,c in l.items())+cc[0]+cc[1]*mu[0]+cc[2]*mu[1],k
for _ in range(30): chk()
def zero_sectors():
    x=sympy.symbols('x0:5'); m1,m2=sympy.symbols('m1 m2',positive=True); z=set()
    for m in range(32):
        L=[j for j in range(5) if m>>j&1]; A=sympy.zeros(2,2);B=sympy.zeros(2,1);Cc=0
        for j in L:
            c,p,ms=FAM[j]
            for a in range(2):
                B[a]+=x[j]*c[a]*p
                for b in range(2): A[a,b]+=x[j]*c[a]*c[b]
            Cc+=x[j]*(p*p-(m1 if ms=='u1' else m2 if ms=='u2' else ms))
        U=sympy.expand(A.det())
        if U==0: z.add(m); continue
        F=sympy.expand(U*Cc-(B.T*A.adjugate()*B)[0,0])
        mon=sympy.Poly(U+F,*[x[j] for j in L]).monoms()
        r=sympy.Matrix([[a-b for a,b in zip(q,mon[0])] for q in mon[1:]]).rank() if len(mon)>1 else 0
        if r<len(L): z.add(m)
    return z
ZS=zero_sectors(); sec=lambda n:sum(1<<j for j in range(5) if n[j]>0)
key=lambda n:(sum(v>0 for v in n),sec(n),sum(v for v in n if v>0),-sum(v for v in n if v<0),n)
def sp_(u,v):
    lin={};cst=[Fr(0)]*3
    for i,x in enumerate(u):
        for j,y in enumerate(v):
            if not x*y: continue
            if i==2 and j==2: cst[0]+=x*y; continue
            k=('P',min(i,j)) if 2 in (i,j) else (min(i,j),max(i,j)); l,cc=SP[k]
            for a,c in l.items(): lin[a]=lin.get(a,0)+x*y*c
            for t in range(3): cst[t]+=x*y*cc[t]
    return lin,cst
def raw(seed):
    out=[]
    for i in range(2):
        for v in ((1,0,0),(0,1,0),(0,0,1)):
            eq={}
            def add(n,c4):
                n=tuple(n)
                if sec(n) in ZS: return
                a=eq.get(n,(Fr(0),)*4); eq[n]=tuple(x+y for x,y in zip(a,c4))
            if v[i]: add(seed,(0,1,0,0))
            for j,(c,p,_) in enumerate(FAM):
                if not seed[j] or not c[i]: continue
                lin,cst=sp_(v,(c[0],c[1],p)); f=-2*seed[j]*c[i]; b=list(seed); b[j]+=1
                if any(cst): add(b,(f*cst[0],0,f*cst[1],f*cst[2]))
                for l,y in lin.items(): e=list(b); e[l]-=1; add(e,(f*y,0,0,0))
            eq={k:x for k,x in eq.items() if any(x)}
            if eq: out.append(eq)
    return out
md=lambda f:f.numerator*pow(f.denominator,-1,PR)%PR
class Mod:
    conv=staticmethod(lambda a,b=0,c=0,e=0:(md(Fr(a))+md(Fr(b))*V0[0]+md(Fr(c))*V0[1]+md(Fr(e))*V0[2])%PR)
    add=staticmethod(lambda a,b:(a+b)%PR); mul=staticmethod(lambda a,b:a*b%PR); neginv=staticmethod(lambda a:-pow(a,-1,PR)%PR); one=1
kf=lambda f:KF(Fr(f).numerator)/KF(Fr(f).denominator)
class Sym:
    conv=staticmethod(lambda a,b=0,c=0,e=0:kf(a)+kf(b)*D+kf(c)*U1+kf(e)*U2)
    add=staticmethod(lambda a,b:a+b); mul=staticmethod(lambda a,b:a*b); neginv=staticmethod(lambda a:-1/a); one=KF(1)
sys.path.insert(0,'../drsplit'); import ctsym as CT
CT.key=key; solve=CT.solve; resolver=CT.resolver
def seeds(targets,rext,sext):
    CT.ZS=ZS; CT.sec=sec; return CT.seeds(targets,rext,sext)
LR,LT=pickle.load(open(f'lp_{fam}.pkl','rb'))
dS=sympy.Symbol('d')
def tok(f):
    num,den=sympy.fraction(sympy.factor(f)); g=lambda p:sum((kf(sympy.Rational(c))*D**m for (m,),c in sympy.Poly(sympy.expand(p),dS).terms()),KF(0)); return g(num)/g(den)
def massive(L,ctrl=False):
    out={}
    for e,v in L.items():
        n=[0]*5
        for j,x in enumerate(e): n[perm[j]]=-x
        terms=[(tuple(n),tok(v)+(1 if ctrl and e==ctrl else 0))]
        for j,mu in ((0,U1),(1,U2)):
            new=[]
            for t,c in terms:
                m=1-t[j]                           # (A+mu)^m / A
                for r in range(m+1):
                    q=list(t); q[j]=1-r; new.append((tuple(q),c*comb(m,r)*mu**(m-r)))
            terms=new
        for t,c in terms: out[t]=out.get(t,KF(0))+c
    return {t:c for t,c in out.items() if c!=0}
t0=time.time(); A=massive(LR); B=massive(LT); Ac=massive(LR,ctrl=sorted(LR)[3])
targets={t for t in set(A)|set(B)|set(Ac) if sec(t) not in ZS}
S=seeds(targets,1,1); eqs=[]
for s in S:
    for q in raw(s): eqs.append((len(eqs),q))
print(fam,'targets',len(targets),'seeds',len(S),'equations',len(eqs),flush=True)
R,use=solve(eqs,Mod,True)
need=set();st=[t for t in targets if t in R];seen=set()
while st:
    k=st.pop()
    if k in seen: continue
    seen.add(k)
    for u in use[k]:
        if isinstance(u,tuple): st.append(u[1])
        else: need.add(u)
    st+=[k2 for k2 in R[k] if k2 in R]
mm=resolver(R,Mod); print('needed',len(need),'masters (mod p)',sorted({k for t in targets for k in mm(t)}),round(time.time()-t0,1),flush=True)
RS,_=solve([e for e in eqs if e[0] in need],Sym,False); rs=resolver(RS,Sym); print('symbolic done',round(time.time()-t0,1),flush=True)
def red(X):
    o={}
    for t,c in X.items():
        if sec(t) in ZS: continue
        for m,cm in rs(t).items(): o[m]=o.get(m,KF(0))+c*cm
    return {m:v for m,v in o.items() if v!=0}
a=red(A); b=red(B); ac=red(Ac)
for m in sorted(set(a)|set(b)): print(' master',m,'soft-leading / two-loop =',(a.get(m,KF(0))/b[m]) if m in b else 'only soft side',flush=True)
print(fam,'lambda=4: difference zero in Q(d,mu1,mu2):',all(a.get(m,KF(0))-4*b.get(m,KF(0))==0 for m in set(a)|set(b)))
print(fam,'control (one label coefficient +1): zero?',all(ac.get(m,KF(0))-4*b.get(m,KF(0))==0 for m in set(ac)|set(b)),'| t',round(time.time()-t0,1))
