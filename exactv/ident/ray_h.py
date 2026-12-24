"""orders of the 16 terms and of natural groups on the rays with a piece of order < 0, exact in Q(d): expansion in t along the ray, class sums merged by the leading exponent.  Order = nu.v - 2 ord U + ord(numerator), at d = 4 as in Data.oM"""
from cmp_h import *; import sys
Rt=fmpq_mpoly_ctx.get(['a%d'%i for i in range(6)]+['d','t'],Ordering.degrevlex); g=Rt.gens(); t=g[7]; NT=4
def ser(P,v):
    """polynomial in alpha -> (order, list of coefficients in alpha)"""
    r={}
    for e,c in P.to_dict().items(): e=tuple(map(int,e)); o=sum(x*y for x,y in zip(e,v)); r.setdefault(o,{})[e+(0,0)]=c
    o0_=min(r); return o0_,[Rt.from_dict(r.get(o0_+k,{})) for k in range(NT)]
class S:
    """truncated series  t^o * sum c_k t^k / L^e with common polynomial denominators kept as quotients (num, den)"""
    def __init__(s,o,c): s.o,s.c=o,c
def q_add(a_,b_): 
    n,m=a_; p,q=b_
    if n==0: return b_
    if p==0: return a_
    if m==q: return (n+p,m)
    g_=m.gcd(q); return (n*(q//g_)+p*(m//g_),m*(q//g_))
def q_mul(a_,b_):
    n,m=a_[0]*b_[0],a_[1]*b_[1]
    if n==0: return (n,Rt.constant(1))
    g_=n.gcd(m); return (n//g_,m//g_)
Z=(Rt.constant(0),Rt.constant(1)); I=(Rt.constant(1),Rt.constant(1))
def mul(a_,b_): return S(a_.o+b_.o,[__import__('functools').reduce(q_add,[q_mul(a_.c[i],b_.c[k-i]) for i in range(k+1)],Z) for k in range(NT)])
def add(a_,b_):
    if all(c[0]==0 for c in a_.c): return b_
    if all(c[0]==0 for c in b_.c): return a_
    o=min(a_.o,b_.o); f=lambda s,k: s.c[k+o-s.o] if 0<=k+o-s.o<NT else Z
    return S(o,[q_add(f(a_,k),f(b_,k)) for k in range(NT)])
def inv(P,v):
    o,c=ser(P,v); L=c[0]; r=[(Rt.constant(1),L)]
    for k in range(1,NT): r.append(__import__('functools').reduce(q_add,[q_mul((-c[j],L),r[k-j]) for j in range(1,k+1)],Z))
    return S(-o,r)
def pos(P,v): o,c=ser(P,v); return S(o,[(x,Rt.constant(1)) for x in c])
def const(c): return S(0,[(c,Rt.constant(1))]+[Z]*(NT-1))
def run(v):
    T=lean_terms(); S1,S2=a[1]+a[4],a[2]+a[5]; mw=sum(n*x for n,x in zip(NU,v)); out={}
    grp=[(n,(n,)) for n in T]+[('1-A-B+AB',('1','A','B','AB')),('C total',('C','CA','CB','CAB')),('1-A-B+AB-C total',('1','A','B','AB','C','CA','CB','CAB')),('D+CD',('D','CD')),('E+CE',('E','CE')),('all',tuple(T))]
    info={}
    for m in CLS:
        s_,uo,bn=A1,a[0]+a[3],a[3]
        if m[0]=='K': s_=s_*S1; uo=uo*S1+a[1]*a[4]; bn=bn*S1+a[1]*a[4]
        if m[1]=='K': uo=uo*S2+a[2]*a[5]*s_; bn=bn*S2+a[2]*a[5]*s_; s_=s_*S2
        oS,cS=ser(s_,v); ou,cu=ser(uo,v)
        # exponent: leading order-0 part, flat if a piece has negative order
        def lead(n,q): o1_,c1_=ser(n,v); o2,c2=ser(q,v); return o1_-o2,(c1_[0],c2[0])
        ex=[lead(bn**2,uo*s_),lead(a[4]**2,S1) if m[0]!='S' else lead(a[1],A1),lead(a[5]**2,S2) if m[1]!='S' else lead(a[2],A1)]
        flat=any(o<0 for o,_ in ex); ph=(Rt.constant(0),Rt.constant(1))
        for o,q in ex:
            if o==0: ph=q_add(ph,q)
        gg=ph[0].gcd(ph[1]) if ph[0]!=0 else ph[1]; ph=(ph[0]//gg,ph[1]//gg); lu=(uo*S1*S2); lu=lu  # U = uo S1 S2 / s_
        o3,c3=ser(uo*S1*S2,v); Ul=q_mul((c3[0],Rt.constant(1)),(Rt.constant(1),cS[0])); W_=[inv(S1,v),mul(pos(a[4],v),inv(S1,v)),inv(S2,v),mul(pos(a[5],v),inv(S2,v)),mul(pos(s_,v),inv(uo,v)),mul(pos(bn,v),inv(uo,v)),mul(pos(a[1]*a[4],v),inv(S1,v)),mul(pos(a[2]*a[5],v),inv(S2,v))]
        
        # first correction of exp(-E) U^(-d/2): 1 + t c1, c1 = -E_1 - (d/2) U_1/U_0 ; enough for the orders <= 0 when the lowest order is >= -1
        c1=Z
        if not flat:
            for (n,q) in ((bn**2,uo*s_),(a[4]**2,S1) if m[0]!='S' else (a[1],A1),(a[5]**2,S2) if m[1]!='S' else (a[2],A1)):
                z_=mul(pos(n,v),inv(q,v))
                if 0<=1-z_.o<NT: c1=q_add(c1,(-z_.c[1-z_.o][0],z_.c[1-z_.o][1]))
            uu=mul(pos(uo*S1*S2,v),inv(s_,v)); c1=q_add(c1,q_mul((-g[6]*fmpq(1,2),Rt.constant(1)),q_mul(uu.c[1],(uu.c[0][1],uu.c[0][0]))))
        COR=S(0,[I,c1]+[Z]*(NT-2))
        lc=ph[1].leading_coefficient(); info[m]=(flat,(str(ph[0]/lc),str(ph[1]/lc),str(Ul)),W_,o3-oS,COR)
    for nm,ns in grp:
        cl={}
        for m,P in total(T,ns).items():
            flat,key,W_,oU,COR=info[m]
            if flat: continue
            Q=mean(P); pw={}
            def p_(i,k):
                if k==0: return const(Rt.constant(1))
                if (i,k) not in pw: pw[i,k]=mul(p_(i,k-1),W_[i])
                return pw[i,k]
            by={}
            for e,c in Q.to_dict().items(): e=tuple(map(int,e)); by.setdefault(e[:8],{})[(0,)*6+(e[8],0)]=c
            low=min(sum(W_[i].o*k for i,k in enumerate(e)) for e in by); s=S(0,[Z]*NT)
            for e,D in by.items():
                if sum(W_[i].o*k for i,k in enumerate(e))+mw-2*oU>0: continue
                tt=const(Rt.from_dict(D))
                for i,k in enumerate(e):
                    if k: tt=mul(tt,p_(i,k))
                s=add(s,tt)
            assert low+mw-2*oU>=-1; cl.setdefault(key,[]).append((mw-2*oU,mul(s,COR)))
        res=[]
        for key,L in cl.items():
            s=S(0,[Z]*NT); sh=L[0][0]
            for z,x in L: assert z==sh; s=add(s,x)
            r=next((s.o+k+sh for k in range(NT) if s.c[k][0]!=0 and s.o+k+sh<=0),None); res.append('>=1' if r is None else r)
        out[nm]=sorted(map(str,res))
    print('ray',v,{k:' '.join(x) if x else 'flat' for k,x in out.items()},flush=True)
if __name__=='__main__':
    for z in sys.argv[1:]: run(tuple(map(int,z.split(','))))
