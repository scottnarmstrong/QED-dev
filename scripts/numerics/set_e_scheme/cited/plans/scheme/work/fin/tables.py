"""Forest terms of every vertex graph (word,s) -> text tables for fin.cpp.  usage: tables.py"""
from gen import *
WORDS=dict(zip('abcdefghij',['010212','010221','012012','012021','011202','012102','012201','011220','012120','012210'])); WORDS.update({'2a':'0101','2b':'0110','1a':'00'})
def blocks(word,s):
    n=len(word)//2; pos={i:[k for k,c in enumerate(word) if c==str(i)] for i in range(n)}; out=[]
    for k in range(1,n):
        for S in itertools.combinations(range(n),k):
            if k==2:
                (a,b),(c,d)=pos[S[0]],pos[S[1]]
                if b<c or d<a: continue
            lo=min(pos[i][0] for i in S); hi=max(pos[i][1] for i in S); ex=[k_ for k_ in range(lo,hi+1) if int(word[k_]) not in S]; mu=lo<=s<hi; m=len(ex)+mu
            if m<=1: out.append(dict(S=frozenset(S),lo=lo,hi=hi,type='SE' if m==0 else 'VX',mu=mu,v=None if not ex else int(word[ex[0]])))
    return out
def tokens(word,s,lo,hi,skip,rep):
    """tokens for vertices lo..hi (inclusive) and the segments between; rep: {(lo,hi):token list}; skip photons: those treated inside rep"""
    t=[];k=lo
    while k<=hi:
        r=[b for b in rep if b[0]==k]
        if r: b=max(r,key=lambda z:z[1]); t+=rep[b]; k2=b[1]
        else: t.append(('v',int(word[k]))); k2=k
        if k2<hi:
            if k2==s: t+=[('l',s,1),('m',),('l',s,-1)]
            else: t.append(('l',k2,1 if k2<s else -1))
        k=k2+1
    return t
class Table:
    def __init__(T): T.ctx={}; T.poly={}; T.P=[]; T.prods=[]
    def context(T,word,s,loops,lines):   # sigma: +1 left of mu, -1 right, 0 for the segment of mu (its two halves average out)
        key=(tuple(sorted(loops)),tuple(sorted(lines)))
        if key not in T.ctx: T.ctx[key]=len(T.ctx)
        return T.ctx[key]
    def pol(T,ctx,p):
        key=(ctx,tuple(sorted(p.items())))
        if key not in T.poly: T.poly[key]=len(T.P); T.P.append((ctx,p))
        return T.poly[key]
cache={}
def st(tok,mode):
    # relabel classes to canonical order for caching
    key=(tuple(tok),mode)
    if key not in cache: cache[key]=strings(tok,mode)
    return cache[key]
def covers(word,i): p=[k for k,c in enumerate(word) if c==str(i)]; return set(range(p[0],p[1]))
def uvterms(T,word,s,lo,hi,loops,final):
    """sum over UV forests of the graph on vertices lo..hi; final: (mode) of the top string. returns list of (coef, [polyids], [('F',ctx)|('a',i)])"""
    n=len(word)//2; bl=[b for b in blocks(word,s) if b['S']<frozenset(loops)]; out=[]
    comp=lambda a,b: a['S']<b['S'] and a['lo']>b['lo'] or b['S']<a['S'] and b['lo']>a['lo'] or a['hi']<b['lo'] or b['hi']<a['lo']
    comp2=lambda a,b: (a['S']<b['S']) or (b['S']<a['S']) or (not a['S']&b['S'] and (a['hi']<b['lo'] or b['hi']<a['lo']))
    fos=[f for k in range(len(bl)+1) for f in itertools.combinations(bl,k) if all(comp2(a,b) for a,b in itertools.combinations(f,2))]
    def expand(b,fo):
        """list of (coef, polys, exps, token replacing block b), including nested blocks of the forest"""
        sub=[c for c in fo if c['S']<b['S']]; mx=[c for c in sub if not any(c['S']<d['S'] for d in sub)]; own=b['S']-frozenset().union(*[c['S'] for c in mx]) if mx else b['S']; res=[]
        left=b['lo']-1; side=1 if left<s else -1
        if left<0: left=None
        cls=(b['lo']-1) if b['lo']>0 else b['hi']; side=1 if b['lo']-1<s and b['hi']<=s else -1
        # block SE without mu: mu is at s<lo or s>=hi ; left of mu <=> hi<=s
        for combo in itertools.product(*[expand(c,fo) for c in mx]):
            cf=1.; ps=[]; ex=[]; rep={}
            for c,(q,p,e,tk) in zip(mx,combo): cf*=q; ps+=p; ex+=e; rep[(c['lo'],c['hi'])]=tk
            tok=tokens(word,s,b['lo'],b['hi'],None,rep); lines={t[1] for t in tok if t[0]=='l'}; cx=T.context(word,s,own,lines); sh=[('a',i) for i in sorted(own)]
            def push(mode,q,exps,tkn):
                p=st(tok,mode)
                if p: res.append((cf*q,ps+[T.pol(cx,p)],ex+exps,tkn))
            if b['type']=='VX': push('V',1,sh,[('m',)] if b['mu'] else [('v',b['v'])])
            else:
                I=[('i',cls,side)]; U=[('1',)]
                push('W',1,sh,I)
                if len(b['S'])==1: push('os',1,[('F',cx)],U); push('W',-1,sh,U)      # on-shell mass row (D1),(D2)
                else: push('Q',1,sh,U)                                               # sharp mass for two-loop blocks (D3)
        return res
    for fo in fos:
        mx=[c for c in fo if not any(c['S']<d['S'] for d in fo)]; own=frozenset(loops)-frozenset().union(*[c['S'] for c in mx]) if mx else frozenset(loops)
        for combo in itertools.product(*[expand(c,fo) for c in mx]):
            cf=(-1.)**len(fo); ps=[]; ex=[]; rep={}
            for c,(q,p,e,tk) in zip(mx,combo): cf*=q; ps+=p; ex+=e; rep[(c['lo'],c['hi'])]=tk
            tok=tokens(word,s,lo,hi,None,rep); lines={t[1] for t in tok if t[0]=='l'}; cx=T.context(word,s,own,lines); p=st(tok,final)
            if p: out.append((cf,ps+[T.pol(cx,p)],ex+[('F',cx)]))
    return out
ONEP={():1.}
def soft1(T,word,s,i,lines): c=T.context(word,s,(i,),lines); return T.pol(c,ONEP),('F',c)
def softD(T,word,s,i,lines): c=T.context(word,s,(i,),lines); e=min(lines); return T.pol(c,{():1.,(('y',e),('y',e)):-1.,(('C',e,e),):4.}),('F',c)
def soft2(T,word,s,lines): c=T.context(word,s,(0,1) if isinstance(lines,set) else lines[0],lines if isinstance(lines,set) else lines[1]); return T.pol(c,ONEP),('F',c)
def one(T,word,s,i,mode):   # one-loop hard vertex block of photon i with mu inside
    p=[k for k,c in enumerate(word) if c==str(i)]; tok=tokens(word,s,p[0],p[1],None,{}); c=T.context(word,s,(i,),{t[1] for t in tok if t[0]=='l'}); return T.pol(c,st(tok,mode)),('F',c)
def soft(T,f,word,s):
    """soft terms with their sign in the subtracted density (N-units: overall (-1)^n is applied by fin.cpp)"""
    o=[]; mul=lambda cf,*fs:o.append((cf,[x[0] for x in fs],[x[1] for x in fs]))
    if f=='2b' and s==1: mul(-4,soft1(T,word,s,0,{0,2}),one(T,word,s,1,'F2'))
    if f in 'ij' and len(f)==1 and s in(1,2,3):
        g=soft1(T,word,s,0,{0,4})
        for cf,ps,ex in uvterms(T,word,s,1,4,(1,2),'F2'): o.append((-4*cf,ps+[g[0]],ex+[g[1]]))
    if f=='j' and s==2:
        F=one(T,word,s,2,'F2'); mul(-16,soft2(T,word,s,((0,1),{0,1,3,4})),F); mul(16,soft1(T,word,s,0,{0,4}),soft1(T,word,s,1,{1,3}),F)
    if f=='h' and s in(1,3):
        m,q=(1,2) if s==1 else (2,1); F=one(T,word,s,m,'F2'); k0={0,2,4}; ln={1:1,2:3}[q]; c=T.context(word,s,(q,),{ln}); gD=softD(T,word,s,0,k0); g0=soft1(T,word,s,0,k0); Y=('y',ln); X=('d',ln)
        # C: -4 P1 [ (c1+2 delta cm) e^{-Phi} - c1 e^{-a} ] D g , c1=-2y, cm=4-2y ; subtracted with sign -
        kh={(Y,):-2.,(X,):8.,tuple(sorted((X,Y))):-4.}
        o.append((4,[T.pol(c,kh),gD[0],F[0]],[('F',c),gD[1],F[1]])); o.append((-4,[T.pol(c,{(Y,):-2.}),gD[0],F[0]],[('a',q),gD[1],F[1]]))
        # D: 16 P1 [ label(3,1) - V^-2 e^{-Phi} g ]
        mul(-16,soft2(T,word,s,((0,q),k0|{ln})),F); o.append((16,[T.pol(c,ONEP),g0[0],F[0]],[('F',c),g0[1],F[1]]))
        # T_C(T_D): -16 P1 V^-2 e^{-Phi} delta D g ; enters with +
        o.append((-16,[T.pol(c,{(X,):1.}),gD[0],F[0]],[('F',c),gD[1],F[1]]))
    if f in 'be' and len(f)==1:
        # b: word 010221, s=3, soft E photon 1 on {2,4}, block of photon 0 on {0,1} around the soft vertex; e is the mirror image 011202: s=1
        if f=='b' and s==3: e_,h_,m,le,lh=1,0,2,{2,4},{0,1}
        elif f=='e' and s==1: e_,h_,m,le,lh=0,2,1,{0,2},{3,4}
        else: return o
        F=one(T,word,s,m,'F2'); g=soft1(T,word,s,e_,le); pr=[k for k,c in enumerate(word) if c==str(h_)]; a,b=sorted(lh)
        tk=[('v',h_),('l',a,1),('m',),('l',b,1),('v',h_)]; c=T.context(word,s,(h_,),lh); f1=st(tk,'F1'); v=st(tk,'V')
        o.append((-4,[T.pol(c,f1),g[0],F[0]],[('F',c),g[1],F[1]])); o.append((4,[T.pol(c,v),g[0],F[0]],[('a',h_),g[1],F[1]]))
        mul(-16,soft2(T,word,s,(tuple(sorted((e_,h_))),lh|le)),F); mul(16,soft1(T,word,s,h_,lh),g,F)
    if f=='g' and s==2: mul(-16,soft2(T,word,s,((0,1),{0,1,3,4})),one(T,word,s,2,'F2'))
    return o
def write(f):
    word=WORDS[f]; n=len(word)//2; ns=2*n-1; L=[f'{n} {ns}']
    for s in range(ns):
        T=Table(); T.prods=uvterms(T,word,s,0,2*n-1,tuple(range(n)),'F2'); nuv=len(T.prods)
        bl=[(''.join(map(str,sorted(b['S']))),b['type'],b['mu']) for b in blocks(word,s)]
        so=soft(T,f,word,s); T.prods+=so
        L.append(f'S {s} {len(T.ctx)} {len(T.P)} {len(T.prods)}')
        for (lo,li),c in sorted(T.ctx.items(),key=lambda z:z[1]): L.append(f'{len(lo)} '+' '.join(map(str,lo))+f' {len(li)} '+' '.join(map(str,li)))
        for c,p in T.P:
            L.append(f'{c} {len(p)}')
            for m,cf in sorted(p.items()): L.append(f'{cf:.17g} {len(m)} '+' '.join(f'{v[0]} {v[1]} {v[2] if len(v)>2 else 0}' for v in m))
        for cf,ps,ex in T.prods: L.append(f'{cf:.17g} {len(ps)} '+' '.join(map(str,ps))+f' {len(ex)} '+' '.join(f'{a} {b}' for a,b in ex))
        for cu in range(1): pass
        L.append(' '.join(''.join(sorted(set(str(i) for i in range(n) if e in covers(word,i)))) for e in range(ns)))
        print(f,s,'UV blocks',bl,'products',nuv,'+',len(so),'contexts',len(T.ctx),'monomials',sum(len(p) for _,p in T.P),flush=True)
    open(f'T_{f}.txt','w').write('\n'.join(L)+'\n')
if __name__=='__main__':
    import multiprocessing as M
    fs=sys.argv[1].split(',') if len(sys.argv)>1 else list(WORDS)
    with M.Pool(min(12,len(fs))) as p: p.map(write,fs,chunksize=1)
