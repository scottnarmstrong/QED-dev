"""Traces of Dirac matrices in d dimensions, used by projector.py."""
from flint import fmpq_mpoly_ctx, Ordering, fmpq
import functools, itertools, pickle, sys
sys.setrecursionlimit(100000)
ctx=fmpq_mpoly_ctx.get(('d','T','U','D1','D2','D3','D4','D5'),Ordering.lex)
d,T,U,D1,D2,D3,D4,D5=ctx.gens(); one=ctx.constant(1); zero=ctx.constant(0); h=fmpq(1,2)
k1k1=D1+T;k2k2=D2+U;q11=D3+1;q22=D4+1;q33=D5+1
pk1=(q11-k1k1-1)*h; pk2=(q22-k2k2-1)*h; kk=(q33-q11-q22+1)*h
dot={('p','p'):one,('1','1'):q11,('2','2'):q22,('3','3'):q33,('1','p'):1+pk1,('2','p'):1+pk2,('3','p'):1+pk1+pk2,
 ('1','2'):1+pk1+pk2+kk,('1','3'):q11+pk2+kk,('2','3'):q22+pk1+kk}
def dt(x,y): return dot[(x,y) if (x,y) in dot else (y,x)]
VEC='p123'
@functools.lru_cache(None)
def tr(w):   # normalised trace Tr 1 = 1; w string, lower-case letters a.. (not p) are contracted index pairs
    n=len(w)
    if n==0: return one
    if n%2: return zero
    # adjacent (cyclic) equal letters / nearest equal pair
    best=None
    pos={}
    for i,c in enumerate(w): pos.setdefault(c,[]).append(i)
    for c,l in pos.items():
        if len(l)>1:
            for i in range(len(l)):
                a=l[i];b=l[(i+1)%len(l)]; g=(b-a)%n
                key=(g,c in VEC)
                if best is None or key<best[0]: best=(key,a,c)
    if best is None:
        if n==2: return dt(w[0],w[1])
        x=w[0]; s=zero
        for i in range(1,n):
            s+= (-1)**(i-1)*dt(x,w[i])*tr(w[1:i]+w[i+1:])
        return s
    (g,isv),a,c=best; w=w[a:]+w[:a]
    if g==1: return (dt(c,c) if isv else d)*tr(w[2:])
    y=w[1]; mid=w[2:g]; rest=w[g+1:]
    if isv:
        if y in VEC: t1=2*dt(c,y)*tr(mid+c+rest)
        else: # y index gamma: 2 c_y : replace other occurrence of y by slash c
            r=(mid+c+rest).replace(y,c,1); t1=2*tr(r)
    else: t1=2*tr(mid+y+rest)
    return t1-tr(y+c+mid+c+rest)
# chains: list of (coef, word) with symbols; propagator numerators expand (q+1)
def expand(items):
    """items: list of tokens: letter -> gamma; ('S',v) -> (vslash+1)"""
    out=['']
    for it in items:
        if isinstance(it,tuple): out=[o+it[1] for o in out]+out
        else: out=[o+it for o in out]
    return out
DEN={'1':2,'2':3,'3':4}
def project(chain,mu_slots,which='F2'):
    """chain: tokens, e.g. ['a',('S','1'),'b',('S','3'),'b',('S','1'),'a'] ; insert gamma^m into every propagator, F2 or F1.
    returns {den exps(5): poly}"""
    res={}
    def acc(den,p): res[den]=res.get(den,zero)+p
    props=[i for i,t in enumerate(chain) if isinstance(t,tuple)]
    def den(ps):
        e=[0]*5
        for v in ps: e[DEN[v]]+=1
        return tuple(e)
    A=lambda: ('S','p')
    base=[chain[i][1] for i in props]
    for i in (props if mu_slots is None else mu_slots):
        v=chain[i][1]
        # V^mu
        ch=chain[:i]+[('S',v),'m',('S',v)]+chain[i+1:]
        dn=den(base+[v])
        def T0(left,right,coef):   # Tr[left  m-structure right * chain]; chain is Gamma, projector M_mu (p2 side..)
            s=zero
            for w in expand(left+right): s+=tr(w)
            acc(dn_cur[0],coef*s)
        dn_cur=[dn]
        G=list(ch)
        def Gp():  # contract m with p
            return [('p' if t=='m' else t) for t in G]
        if which=='F1':
            T0([A()],Gp(),one); continue
        c=1/fmpq(1)
        # F2 = 1/((d-2) t) Tr[M_mu (V^mu+q_nu T^{nu mu})]; order: ubar(p2) Gamma u(p1): Tr[(p1+1) M (p2+1) Gamma]
        # X=(g_mu-n_mu)/2.  We return numerator times 8(d-1): common factor 1/(8(d-1)(d-2)) applied later
        K=8*(d-1)
        # -1/8[a X (a+1)+(a+1) X a]
        for L_,R_ in ((['p'],[A()]),([A()],['p'])):
            T0(L_+['m']+R_,G,-K*fmpq(1,16)); T0(L_+R_,Gp(),K*fmpq(1,16))
        # (a+1)[g_mu/8 - 1/2 n_mu(3/8+(d-2)/4)](a+1)
        T0([A(),'m',A()],G,K*fmpq(1,8)); T0([A(),A()],Gp(),-K*h*(fmpq(3,8)+(d-2)*fmpq(1,4)))
        # -1/4 1/(d-1) (g_e X g_e - a X a)
        T0(['e','m','e'],G,-one); T0(['e','e'],Gp(),one); T0(['p','m','p'],G,one); T0(['p','p'],Gp(),-one)
        # T part: 1/(d-1) * 1/2[(a+1) X gperp_n - gperp_n X (a+1)] T^{n m}; X=(m - n_m)/2 ; 8(d-1)*1/(d-1)*1/2*1/2=2
        # derivative d/dq_n of propagators: momentum p+q/2 after vertex (left of m in chain), -q/2 right of m: dS=-(+-1/2) S g^n S
        # chain reads ubar(p2) ... u(p1): left tokens carry p2
        for j in props:
            for side in ((+1,-1) if j==i else ((+1,) if j<i else (-1,))):
                vj=chain[j][1]
                if j==i:
                    mid=[('S',v),'n',('S',v),'m',('S',v)] if side>0 else [('S',v),'m',('S',v),'n',('S',v)]
                    ct=chain[:i]+mid+chain[i+1:]
                else:
                    ct=[]
                    for q,t in enumerate(chain):
                        if q==i: ct+=[('S',v),'m',('S',v)]
                        elif q==j: ct+=[('S',vj),'n',('S',vj)]
                        else: ct.append(t)
                cf=-h*side; dn_cur[0]=den(base+[v,vj])
                rep=lambda c,m: [m.get(t,t) if isinstance(t,str) else t for t in c]
                # (p1+1) first: Tr[(p1 side) X (p2 side) Gamma]; p1=p-q/2 left, p2=p+q/2 right
                # M linear in q: -1/2 qs X (a+1) + 1/2 (a+1) X qs
                for sgn,L_,R_ in ((1,[A()],['N']),(-1,['N'],[A()])):
                    for nu in (0,1):  # gperp_n = g_n - n_n a
                        for mm in (0,1):  # X = (m - n_m)/2
                            f=fmpq(sgn*2)*cf*(-1)**(nu+mm)
                            m={}
                            Nn='n' if nu==0 else 'p'
                            pr=rep(L_,{'N':Nn})+(['m'] if mm==0 else [])+rep(R_,{'N':Nn})
                            if nu: m['n']='p'
                            if mm: m['m']='p'
                            T0(pr,rep(ct,m),f*one)
                dn_cur[0]=dn
    return res
def lower(res,ph):  # include photon denominators, distribute D powers -> integrals
    out={}
    for dn,p in res.items():
        for ex,c in p.terms():
            n=tuple(a+b-e for a,b,e in zip(dn,ph,ex[3:]))
            out.setdefault(n,{}); k=ex[:3]; out[n][k]=out[n].get(k,0)+c
    return {n:{k:v for k,v in q.items() if v!=0} for n,q in out.items() if any(v!=0 for v in q.values())}
S=lambda v:('S',v)
