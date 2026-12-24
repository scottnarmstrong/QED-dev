"""Exact ray certificate, d symbolic: for each ray v of the complete common fan, alpha_i -> t^{v_i} alpha_i, t->0, every coefficient of t^n (n<=0 at d=4) of the
signed sum of the terms (times prod alpha) vanishes, separately in every class (leading U polynomials, leading exponent)."""
import sys,pickle,functools
from fan import *
def wsplit(P,w):    # P(t^w alpha) = sum t^o P_o ; returns (o_min,[P_omin,P_omin+1,...])
    r={}
    for e,c in P.to_dict().items(): r.setdefault(sum(int(e[i])*w[i] for i in range(5)),{})[e]=c
    o=min(r); return o,[R.from_dict(r[o+i]) if o+i in r else zero for i in range(max(r)-o+1)]
class Rt:  # num / prod den^e, dens identified by string key in a table
    __slots__=('n','e'); D={}
    def __init__(s,n,e): s.n=n; s.e=e
def key(P): k=str(P); Rt.D[k]=P; return k
def radd(a,b):
    if a.n==0: return b
    if b.n==0: return a
    e=dict(a.e); 
    for k,v in b.e.items(): e[k]=max(e.get(k,0),v)
    def up(x):
        n=x.n
        for k,v in e.items():
            q=v-x.e.get(k,0)
            if q: n=n*Rt.D[k]**q
        return n
    return Rt(up(a)+up(b),e)
def rmul(a,b):
    if a.n==0 or b.n==0: return Rt(zero,{})
    e=dict(a.e)
    for k,v in b.e.items(): e[k]=e.get(k,0)+v
    return Rt(a.n*b.n,e)
Z=Rt(zero,{}); O1=Rt(one,{})
def sc(a,c): return Rt(a.n*c,a.e)
def smul(a,b,K): 
    r=[Z]*K
    for i in range(K):
        if a[i].n==0: continue
        for j in range(K-i):
            if b[j].n!=0: r[i+j]=radd(r[i+j],rmul(a[i],b[j]))
    return r
def pad(l,K): return (l+[Z]*K)[:K]
def sinv(l,K):      # 1/(P0+tP1+..), polys l
    k=key(l[0]) if l[0]!=one else None; iv=Rt(one,{k:1} if k else {}); x=pad([Rt(p,{}) for p in l],K); r=[iv]
    for n in range(1,K):
        s=Z
        for j in range(1,n+1): s=radd(s,rmul(x[j],r[n-j]))
        r.append(rmul(sc(s,-1),iv))
    return r
def quo(a,b,w,K):
    if a==0: return 0,[Z]*K
    o1,l1=wsplit(a,w); o2,l2=wsplit(b,w); return o1-o2,smul(pad([Rt(p,{}) for p in l1],K),sinv(l2,K),K)
def spowd(l,K):     # (1+t P1/P0+...)^(-d/2)
    iv=sinv(l,K); x=smul(pad([Rt(p,{}) for p in l],K),iv,K); r=[O1]    # x[0]=1
    for n in range(1,K):
        s=Z
        for j in range(1,n+1): s=radd(s,rmul(sc(x[j],(dR*fmpq(-j,2)-(n-j))*fmpq(1,n)),r[n-j]))
        r.append(s)
    return r
def sexp(x,K):      # exp(-x), x[0]=0
    r=[O1]
    for n in range(1,K):
        s=Z
        for j in range(1,n+1): s=radd(s,rmul(sc(x[j],fmpq(-j,n)),r[n-j]))
        r.append(s)
    return r
MC={}
def groupM(z,w):
    """monomials of M in the variables, with coefficient in d"""
    k=id(z)
    if k not in MC:
        c=coeffs(z['M'],['r00','r01','r11','y0','y1','K1']); MC[k]={e:R.from_dict({(0,0,0,0,0,int(q[-1])):v for q,v in p.to_dict().items()}) for e,p in c.items()}
    return MC[k]
VN=['r00','r01','r11','y0','y1','K1']
def ray(ts,v,cut=0,drop=(),coef={}):
    w=[0]*5
    for i,x_ in enumerate(v): w[i]=x_
    cls={}; info=[]
    for z in ts:
        if z['name'] in drop: continue
        ordE=[(wsplit(a,w)[0]-wsplit(b,w)[0]) for a,b in z['E']]
        if min(ordE)<0: info.append((z['name'],'flat')); continue
        base=sum(k*w[AN.index(n)] for n,k in z['nu'].items()); tu=sum(wsplit(U,w)[0] for U in z['Us']); base-=2*tu
        ov={n:(wsplit(a,w)[0]-wsplit(b,w)[0]) for n,(a,b) in z['v'].items()}
        mons=groupM(z,w); om={e:sum(k*ov.get(VN[i],0) for i,k in enumerate(e)) for e in mons if all(k==0 or VN[i] in ov for i,k in enumerate(e))}
        lo=min(om.values())+base
        if lo>cut: info.append((z['name'],lo)); continue
        K=cut-lo+1; info.append((z['name'],lo))
        vs={n:quo(a,b,w,K)[1] for n,(a,b) in z['v'].items()}
        @functools.lru_cache(None)
        def pw(n,k): return [O1]+[Z]*(K-1) if k==0 else smul(pw(n,k-1),vs[n],K)
        S=[Z]*K; byo={}
        # Horner-like grouping: sum over monomials
        for e,c in mons.items():
            if e not in om: continue
            sh=om[e]+base-lo
            if sh>=K: continue
            p=[Rt(c,{})]+[Z]*(K-1)
            for i,k in enumerate(e):
                if k: p=smul(p,pw(VN[i],k),K)
            for i in range(K-sh): S[i+sh]=radd(S[i+sh],p[i])
        for U in z['Us']: S=smul(S,spowd(wsplit(U,w)[1],K),K)
        E0=Z
        for (a,b),o in zip(z['E'],ordE):
            q=quo(a,b,w,K)[1]; q=[Z]*min(o,K)+q[:max(0,K-o)]
            E0=radd(E0,q[0]); S=smul(S,sexp([Z]+q[1:],K),K)
        lU=one
        for U in z['Us']: lU=lU*wsplit(U,w)[1][0]
        f_=fmpq(z['sign'])*z['c']*coef.get(z['name'],1)
        c_=cls.setdefault((str(lU),tu),[]); hit=next((q for q in c_ if radd(q[0],sc(E0,-1)).n==0),None)
        if hit is None: hit=[E0,{}]; c_.append(hit)
        for i in range(K): hit[1][lo+i]=radd(hit[1].get(lo+i,Z),sc(S[i],f_))
    bad=[(k[1],o,len(s.n)) for k,l in cls.items() for h in l for o,s in sorted(h[1].items()) if s.n!=0]
    return bad,info
def load(f,k): L=AN[:4] if f is f2b else AN[:5]; ts=f(k); return ts,L,sorted(fan(ts,L)[2],key=lambda r:(max(map(abs,r)),r))
def jb(a):
    global MC; i,drop,coef=a; return RY[i],ray(TS,RY[i],0,drop,coef)
if __name__=='__main__':
    import multiprocessing,time; mp=multiprocessing.get_context('fork'); f=globals()[sys.argv[1]]; k=sys.argv[2]; ctrl=len(sys.argv)>3
    TS,L,RY=load(f,k); t0=time.time()
    with mp.Pool(12) as p:
        def run(drop=(),coef={}):
            r=list(p.imap_unordered(jb,[(i,drop,coef) for i in range(len(RY))])); return [(v,b,i) for v,(b,i) in r if b],r
        bad,r=run(); pickle.dump(r,open(f'cert_{f.__name__}_{k}.pkl','wb'))
        need=sum(1 for v,(b,i) in r if any(isinstance(q,int) and q<=0 for _,q in i)); print(f.__name__,k,'rays',len(RY),'rays with a term of order<=0',need,'mixed photon rays among them',sum(1 for v,(b,i) in r if v[0]*v[1]<0 and any(isinstance(q,int) and q<=0 for _,q in i)),'FAIL',len(bad),round(time.time()-t0),'s',flush=True)
        for b in bad[:12]: print('   ',b)
        if ctrl:
            for z in TS:
                b,_=run(drop=(z['name'],)); print('control: without',z['name'],'failing rays',len(b),[(x[0],min(o for _,o,_ in x[1])) for x in b[:3]],flush=True)
