# Exact reduction over Q(d). Own IBP generator and solver; uses only the projected integrands proj_all.out (symbolic in d) of the CTDR packet.
# Step 1: elimination mod a prime at a random d, recording which raw IBP equations each needed rule uses.
# Step 2: the same elimination with only those equations, over the field Q(d) (sympy dense univariate fractions).
import itertools,time,sys,random
from fractions import Fraction as Fr
import sympy
from sympy import ZZ,QQ
from sympy.polys.fields import field
K,D=field('d',ZZ)
PR=(1<<61)-1; random.seed(5); D0=random.randrange(PR)
FAM=[((1,0),0),((0,1),0),((-1,0),1),((0,-1),1),((-1,-1),1)]   # loop coefficients, P-coefficient; A3..A5 have mass 1, P^2=1
# scalars: s0=k1.P s1=k2.P s2=k1k1 s3=k1k2 s4=k2k2 in terms of A1..A5 (constants vanish on shell): checked below
H=Fr(1,2)
SP={('P',0):{0:H,2:-H},('P',1):{1:H,3:-H},(0,0):{0:Fr(1)},(1,1):{1:Fr(1)},(0,1):{4:H,2:-H,3:-H}}
def chk():
    import random as r
    v=[[r.randrange(-9,9) for _ in range(6)] for _ in range(2)]
    P=[1,0,0,0,0,0]                       # P^2=1, euclidean test vectors
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    A=[]
    for (c,p) in FAM:
        q=[c[0]*a+c[1]*b+p*z for a,b,z in zip(v[0],v[1],P)]; A.append(dot(q,q)-p)
    for k,l in SP.items():
        a=P if k[0]=='P' else v[k[0]]; assert dot(a,v[k[1]])==sum(c*A[j] for j,c in l.items())
for _ in range(20): chk()
def sp(u,v):   # u,v=(c1,c2,p) -> linear in A plus const
    lin={};cst=Fr(0)
    for i,x in enumerate(u):
        for j,y in enumerate(v):
            if not x*y: continue
            if i==2 and j==2: cst+=x*y; continue
            k=('P',min(i,j)) if 2 in (i,j) else (min(i,j),max(i,j))
            for a,c in SP[k].items(): lin[a]=lin.get(a,0)+x*y*c
    return {a:c for a,c in lin.items() if c},cst
def zero_sectors():
    x=sympy.symbols('x0:5'); z=set(); nz=[]
    for m in range(32):
        L=[j for j in range(5) if m>>j&1]
        A=sympy.zeros(2,2);B=sympy.zeros(2,1);C=0
        for j in L:
            c,p=FAM[j]
            for a in range(2):
                B[a]+=x[j]*c[a]*p
                for b in range(2): A[a,b]+=x[j]*c[a]*c[b]
            C+=x[j]*(p*p-p)
        U=sympy.expand(A.det())
        if U==0: z.add(m); continue
        F=sympy.expand(U*C-(B.T*A.adjugate()*B)[0,0])
        mon=sympy.Poly(U+F,*[x[j] for j in L]).monoms()
        r=sympy.Matrix([[a-b for a,b in zip(q,mon[0])] for q in mon[1:]]).rank() if len(mon)>1 else 0
        if r<len(L): z.add(m)
        else: nz.append(tuple(j+1 for j in L))
    return z,nz
ZS,NZ=zero_sectors(); 
sec=lambda n:sum(1<<j for j in range(5) if n[j]>0)
def key(n):
    return (sum(v>0 for v in n),sec(n),sum(v for v in n if v>0),-sum(v for v in n if v<0),n)
def raw(seed):
    out=[]
    for i in range(2):
        for v in ((1,0,0),(0,1,0),(0,0,1)):
            eq={}                         # idx -> (coef of 1, coef of d)
            def add(n,c,dd=0):
                n=tuple(n)
                if sec(n) in ZS: return
                a,b=eq.get(n,(0,0)); eq[n]=(a+c,b+dd)
            if v[i]: add(seed,0,1)
            for j,(c,p) in enumerate(FAM):
                if not seed[j] or not c[i]: continue
                lin,cst=sp(v,(c[0],c[1],p)); f=-2*seed[j]*c[i]
                b=list(seed);b[j]+=1
                if cst: add(b,f*cst)
                for l,y in lin.items():
                    e=list(b);e[l]-=1;add(e,f*y)
            eq={k:x for k,x in eq.items() if x!=(0,0)}
            if eq: out.append(eq)
    return out
class Mod:
    zero=0
    conv=staticmethod(lambda a,b:(int(Fr(a).numerator)*pow(Fr(a).denominator,-1,PR)+int(Fr(b).numerator)*pow(Fr(b).denominator,-1,PR)*D0)%PR)
    add=staticmethod(lambda a,b:(a+b)%PR); mul=staticmethod(lambda a,b:a*b%PR)
    neginv=staticmethod(lambda a:-pow(a,-1,PR)%PR); one=1
class Sym:
    @staticmethod
    def conv(a,b):
        a=Fr(a);b=Fr(b); return K(a.numerator)/K(a.denominator)+K(b.numerator)/K(b.denominator)*D
    add=staticmethod(lambda a,b:a+b); mul=staticmethod(lambda a,b:a*b); neginv=staticmethod(lambda a:-1/a); one=K(1)
def solve(eqs,F,track):
    """eqs: list of (id, raw eq)"""
    rules={};use={}
    for eid,eq in eqs:
        e={k:F.conv(*x) for k,x in eq.items()}; e={k:v for k,v in e.items() if v!=0}; dep={eid}
        while True:
            hit=[k for k in e if k in rules]
            if not hit: break
            k=max(hit,key=key); c=e.pop(k); dep.add(('r',k))
            for k2,c2 in rules[k].items():
                w=F.add(e.get(k2,0) if k2 in e else F.conv(0,0),F.mul(c,c2))
                if w==0: e.pop(k2,None)
                else: e[k2]=w
        if not e: continue
        p=max(e,key=key); s=F.neginv(e.pop(p)); rules[p]={k:F.mul(s,v) for k,v in e.items()}; use[p]=dep
    return rules,use
def resolver(rules,F):
    memo={}
    def res(k):
        if k in memo: return memo[k]
        if k not in rules: memo[k]={k:F.one}; return memo[k]
        o={}
        for k2,c in rules[k].items():
            for k3,c3 in res(k2).items():
                w=F.add(o.get(k3,F.conv(0,0)),F.mul(c,c3))
                if w==0:o.pop(k3,None)
                else:o[k3]=w
        memo[k]=o; return o
    return res
def seeds(targets,rext,sext):
    box={}
    for t in targets:
        m=sec(t); r=sum(v for v in t if v>0)-bin(m).count('1'); s=-sum(v for v in t if v<0)
        sub=m
        while sub:
            if sub not in ZS:
                a,b=box.get(sub,(0,0)); box[sub]=(max(a,r),max(b,s+bin(m).count('1')-bin(sub).count('1')))
            sub=(sub-1)&m
    S=set()
    for m,(R,Sx) in box.items():
        for add in itertools.product(range(max(R,0)+rext+max(Sx,0)+sext+1),repeat=5):
            if sum(x for j,x in enumerate(add) if m>>j&1)<=R+rext and sum(x for j,x in enumerate(add) if not m>>j&1)<=Sx+sext:
                S.add(tuple(1+x if m>>j&1 else -x for j,x in enumerate(add)))
    return sorted(S,key=key)
if __name__=="__main__":
    t0=time.time(); print("nonzero sectors",NZ)
    rawp=eval(open('../ctdr/proj_all.out').read()); rawp.update(eval(open('f1_tables.out').read())); [rawp.pop(k) for k in ('S1d','S1dm','S2d')]   # F1 instead of -Sigma'
    tg={n for v in rawp.values() for n in v}
    # one-loop objects have A2,A4,A5 powers 0: multiply by a spectator tadpole on A4 so that they live in the same family
    lift=lambda name,n:n if name in('S2','W2','X2','X2p') else (n[0],0,n[2],1,0)
    targets={lift(nm,n) for nm,v in rawp.items() for n in v}; targets={t for t in targets if sec(t) not in ZS}
    S=seeds(targets,1,1); eqs=[]
    for s in S:
        for q in raw(s): eqs.append((len(eqs),q))
    print("targets",len(targets),"seeds",len(S),"equations",len(eqs),flush=True)
    R,use=solve(eqs,Mod,True)
    need=set();st=[t for t in targets if t in R];seen=set()
    while st:
        k=st.pop()
        if k in seen: continue
        seen.add(k)
        for u in use[k]:
            if isinstance(u,tuple): st.append(u[1])
            else: need.add(u)
        st+= [k2 for k2 in R[k] if k2 in R]
    print("needed equations",len(need),"rules",len(seen),"t",round(time.time()-t0,1),flush=True)
    mm=resolver(R,Mod); mast={k for t in targets for k in mm(t)}; print("masters",sorted(mast),flush=True)
    sub=[e for e in eqs if e[0] in need]
    RS,_=solve(sub,Sym,False); print("symbolic elimination done",round(time.time()-t0,1),flush=True)
    rs=resolver(RS,Sym)
    TT=(0,0,1,1,0)
    def val(nm):
        o={}
        for n,cs in rawp[nm].items():
            t=lift(nm,n)
            if sec(t) in ZS: continue
            c=sum((K(Fr(x).numerator)/K(Fr(x).denominator)*D**i for i,x in enumerate(cs)),K(0))
            for m,cm in rs(t).items():
                if m in((0,0,1,0,1),(0,0,0,1,1)): m=TT
                o[m]=o.get(m,K(0))+c*cm
        return {m:v for m,v in o.items() if v!=0}
    V={nm:val(nm) for nm in rawp}
    one=lambda nm:(lambda q:(q.get(TT,K(0)),[m for m in q if m!=TT]))(V[nm])
    for nm in('X1','X1p','X1pp','S1','W1','S1m','W1m'):
        a,b=one(nm); assert not b; print(nm,sympy.factor(a.as_expr()))
    X1,X1p,X1pp,S1,W1,S1m,W1m=(one(n)[0] for n in('X1','X1p','X1pp','S1','W1','S1m','W1m'))
    # CT = -d1 F2' - d2 F1' + d1^2 F1''/2 + z1(F2 - d1 F1') + z2 F1 ; in units T * (two-loop)
    def build(kind):
        CT={}
        def ad(c,q):
            for m,v in q.items(): CT[m]=CT.get(m,K(0))+c*v
        # [F2(m0)/(1+F1(m0))] at third order minus F2_3:  z1=-W1, z2=-W2+d1*W1m+W1^2
        ad(-S1,V['X2p']);ad(-X1p,V['S2']);ad(X1p*S1*S1m,{TT:K(1)});ad(S1*S1*X1pp/2,{TT:K(1)})
        s=-1 if kind!='sign of W2' else 1
        ad(-W1,V['X2']);ad(W1*S1*X1p,{TT:K(1)});ad(s*X1,V['W2']);ad(X1*W1*W1,{TT:K(1)})
        if kind!='without W1m': ad(X1*S1*W1m,{TT:K(1)})
        return CT
    import subprocess,re
    src=subprocess.run(['git','-C',__import__('os').environ['QED_ROOT'],'show','origin/he6:QED/ThreeLoopE/SetEBridgeSumData.lean'],capture_output=True,text=True).stdout
    def poly(nm):
        b=re.search(r'def '+nm+r' : Poly :=\s*\[([^\]]*)\]',src).group(1); return sum((K(int(x))*D**i for i,x in enumerate(b.split(','))),K(0))
    names={(0,0,1,1,1):'15',(1,1,0,0,1):'16',TT:'18'}
    for kind in ('F1 form','sign of W2','without W1m'):
        CT=build(kind); print(kind,'| masters',[m for m,v in CT.items() if v!=0])
        for m,v in CT.items():
            if v==0: continue
            L=poly('setEBridgeCtNum'+names[m])/poly('setEBridgeCtDen'+names[m]); print('   I'+names[m],"own - Lean ==0 in Q(d):",v-L==0,"| own - 1.0001 Lean ==0:",v-L*10001/10000==0)
    dens=sorted({str(f) for r in RS.values() for c in r.values() for f,_ in sympy.factor_list(c.denom.as_expr())[1]})
    print("denominator factors in all rules",dens); print("t",round(time.time()-t0,1))
