"""Sector decomposition used for the positivity certificates."""
import sys,json,itertools,random,time,collections; sys.dont_write_bytecode=True; sys.path.insert(0,'../../rays'); import check as K
from multiprocessing import get_context
J=json.load(open(sys.argv[1])); S=J; n=9; TT=S['terms']
def ray(Sb):
    o=Sb>>9&1; v=[2*((Sb>>i&1)-o) for i in range(8)]; v.append(-((Sb>>8&1)-o)); return tuple(v)
SUBS=list(range(1,1023)); RAY={b:ray(b) for b in SUBS}; V=[None]
def exchange(p):
    B=[set(i for i,e in enumerate(m) if e) for m,_ in p]
    if any(max(m)>1 for m,_ in p): return False
    k={frozenset(b) for b in B}
    if len({len(b) for b in B})>1: return False
    return all(any(frozenset(a-{x}|{y}) in k for y in b-a) for a in B for b in B for x in a-b)
def F1(rep=True):
    ok=True; exA={a for X in TT for a,b in X['ex']}; exy={a for a in exA if any(m[8] for m,_ in S['P'][a])}
    for k,p in enumerate(S['P']):
        q=[(m[:8],c) for m,c in p] if k in exy else p
        good=len(p)==1 or exchange([(list(m),c) for m,c in q])
        if not good: ok=False; print('  F1 fails for P',k,len(p))
    rnd=random.Random(1); mon=[[tuple(m) for m,_ in p] for p in S['P']]; tested=0
    M={b:[frozenset(i for i,m in enumerate(p) if (lambda o:o==min(K.dot(q,RAY[b]) for q in p))(K.dot(m,RAY[b]))) for p in mon] for b in rnd.sample(SUBS,0)}
    def mask(b,cache={}):
        if b not in cache:
            r=[]
            for p in mon:
                o=[K.dot(m,RAY[b]) for m in p]; z=min(o); r.append(frozenset(i for i,x in enumerate(o) if x==z))
            cache[b]=r
        return cache[b]
    for _ in range(4000):
        pi=list(range(10)); rnd.shuffle(pi); b=0; cur=None
        for i in pi[:9]:
            b|=1<<i; m=mask(b); cur=m if cur is None else [x&y for x,y in zip(cur,m)]
        if not all(cur): ok=False; print('  chain without common monomial',pi,[k for k,x in enumerate(cur) if not x]); break
    return ok
def F2():
    ex=sorted({tuple(e) for X in TT for e in X['ex']}); o={}
    for b in SUBS:
        O=lambda k:min(K.dot(m,RAY[b]) for m,_ in S['P'][k]); o[b]=[O(a)-O(c) for a,c in ex]
    for b in SUBS:
        c=b
        while True:
            c=(c+1)|b
            if c>1022: break
            if any(x*y<0 for x,y in zip(o[b],o[c])): return False,(b,c)
    return True,len(ex)
def classes(v,T,oP):
    one={(0,)*(n+1):1}; out=[]; LP=lambda p:K.lead(S['P'][p],T[0][0][p],oP[0][p])
    for i,X in enumerate(TT):
        if K.flat(X,oP[0]): continue
        u=one
        for p in X['us']: u=K.pmul(u,LP(p))
        num,den={},one
        for a,b in X['ex']:
            if oP[0][a]==oP[0][b]: num=K.padd(K.pmul(num,LP(b)),K.pmul(LP(a),den)); den=K.pmul(den,LP(b))
        h=next((c for c in out if c[0]==u and K.pmul(c[1],den)==K.pmul(num,c[2])),None)
        if h is None: h=(u,num,den,[]); out.append(h)
        h[3].append(i)
    return [c[3] for c in out]
def relations(j,T,oP,oA,S):
    """search by values modulo a prime; the checker proves what is found"""
    import random; P=2**61-1; rnd=random.Random(3); al=[rnd.randrange(P) for _ in range(n)]; TT=S['terms']; use=collections.Counter(); inT=collections.defaultdict(set)
    ev=lambda p,vals,o:sum(c*__import__('functools').reduce(lambda x,y:x*y%P,[pow(q,e,P) for q,e in zip(al,m)],1) for (m,c),x in zip(p,vals) if x==o)%P
    for i,X in enumerate(TT):
        if K.flat(X,oP[0]): continue
        b=K.dot(S['nu'],V[j])-2*K.kappa(X,oP[0])
        for _,m in X['num']:
            if b+sum(k*oA[0][a] for a,k in m)<=0:
                for a,k in m: inT[a].add(i)
    val={a:ev(S['atoms'][a][0],T[0][1][a],oA[0][a]+oP[0][S['atoms'][a][1]])*pow(ev(S['P'][S['atoms'][a][1]],T[0][0][S['atoms'][a][1]],oP[0][S['atoms'][a][1]]),P-2,P)%P for a in inT}
    size=lambda a:(len([1 for x,c in zip(S['atoms'][a][0],T[0][1][a]) if c==min(T[0][1][a])])+len([1 for c in T[0][0][S['atoms'][a][1]] if c==oP[0][S['atoms'][a][1]]]),a)
    rel={}; base=[]; seen={}
    for a in sorted(inT,key=size):
        v=val[a]
        if v in seen or v==1: continue
        r=None; B=base
        look={val[b]:b for b in B}
        for s in (1,-1):
            for b in B:
                w=s*v*pow(val[b],P-2,P)%P
                if w in look: r=[(s,[(b,1),(look[w],1)])]
                elif (1-w)%P in look: r=[(s,[(b,1)]),(-s,[(b,1),(look[(1-w)%P],1)])]
                else:
                    for c in B:
                        if (w-val[c])%P in look: r=[(s,[(b,1),(c,1)]),(s,[(b,1),(look[(w-val[c])%P],1)])]; break
                        if (1-w-val[c])%P in look: r=[(s,[(b,1)]),(-s,[(b,1),(c,1)]),(-s,[(b,1),(look[(1-w-val[c])%P],1)])]; break
                if r: break
            if r: break
        if r: rel[a]=r
        else: base.append(a); seen[v]=a
    return rel
def one_(b):
    v=RAY[b]; T,oP,oA=K.order_table(S,[v]); t=time.time(); lo=99; kap=0
    for i,X in enumerate(TT):
        if K.flat(X,oP[0]): continue
        ka=K.kappa(X,oP[0]); kap=max(kap,abs(ka)); lo=min(lo,min(K.dot(S['nu'],v)-2*ka+sum(k*oA[0][a] for a,k in m) for _,m in X['num']))
    K.CNT.clear(); K.REL.clear(); K.SUBST.clear()
    if lo>0: return b,'trivial',lo,kap,0,{}
    c=classes(v,T,oP); V[0]=v; K.REL.update({tuple(v):relations(0,T,oP,oA,S)} if 'rel' in sys.argv else {})
    try: K.check_ray(S,0,v,c,T,oP,oA,n); r='ok'
    except K.Bad as e: r=str(e)
    return b,r,lo,kap,time.time()-t,dict(K.CNT)
if __name__=='__main__':
    t0=time.time(); K.check_wf(S,n); print(sys.argv[1],'terms',len(TT),'F1',F1(),'F2',F2(),'%.0fs'%(time.time()-t0),flush=True)
    np_=int(sys.argv[2]) if len(sys.argv)>2 else 1
    if np_==1: R=list(map(one_,SUBS))
    else:
        with get_context('fork').Pool(np_) as p: R=p.map(one_,SUBS,chunksize=4)
    C=[r for r in R if r[1]!='trivial']; bad=[r for r in C if r[1]!='ok']; tot=collections.Counter()
    for r in R:
        for k,q in r[5].items():
            if 'larg' in k: tot[k]=max(tot[k],q)
            elif 'lowest' not in k: tot[k]+=q
    print('rays',len(R),'trivial',len(R)-len(C),'critical',len(C),'orders',sorted(collections.Counter(r[2] for r in C).items()),'(V) ok',len(C)-len(bad),'FAIL',len(bad),'kappa max',max(r[3] for r in R),'l1 max',max(sum(map(abs,v)) for v in RAY.values()),'time %.0fs'%(time.time()-t0)); print({k:v for k,v in tot.items() if '(V)' in k})
    nm=['a1','a2','e0','e1','e2','e3','e4','e5','1/s','1']
    for r in sorted(bad,key=lambda r:bin(r[0]).count('1'))[:12]: print('  bad',[nm[i] for i in range(10) if r[0]>>i&1],r[2],r[1][:90])
