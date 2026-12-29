# gen4: one run of set 3 as a formal program (QED/FourLoop/LineTrace/Run.lean), its target, its bounds.  import gen4; J=gen4.job(word,order,weights)
import sys
from fractions import Fraction as Q
from collections import defaultdict
H=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/')
def idx(a,b):
    if a>b: a,b=b,a
    if b==4: return 10+a
    return sum(4-i for i in range(a))+b-a
class J: pass
def job(w,order,weights,target=True,ks=None,rest0=True):
    """ks: the slots (lines of the word without probe) where the transfer may stand, None: all; rest0: with the part at transfer zero"""
    inK=lambda z: ks is None or z in ks
    s=J(); s.stage=[]; WT=[int(x) for x in weights]; t=open(H+'traces/hosts.map').read().split(); NF,L,N,n0=map(int,t[:4]); t=t[4:]; fams=[]
    for f in range(NF):
        D=[[int(t[a*N+j]) for j in range(N)] for a in range(N)]; t=t[N*N:]; c=[int(x.split(':')[0])-int(x.split(':')[1]) for x in t[:n0]]+[0]*(N-n0); t=t[n0:]; fams.append((D,c))
    jobs=[l.split() for l in open(H+'w/bare.jobs')]; ids=[j for j in jobs if j[2]==w]; fam=int(ids[0][6]); pe=[int(x) for x in ids[0][7]]; D,cst=fams[fam]
    # the letters of the host: the word is written with the photons of the host, so all words of a host have the same scalar products
    w=''.join(chr(65+pe[ord(x)-65]) for x in w); pe=[0,1,2,3]; s.fam=fam
    A=[[Q(x) for x in D[a]]+[Q(int(a==j)) for j in range(N)] for a in range(N)]
    for i in range(N):
        p=next(r for r in range(i,N) if A[r][i]); A[i],A[p]=A[p],A[i]; q=A[i][i]; A[i]=[x/q for x in A[i]]
        for r in range(N):
            if r!=i and A[r][i]: g=A[r][i]; A[r]=[x-g*y for x,y in zip(A[r],A[i])]
    inv=[r[N:] for r in A]
    def eucl(k):
        d={a:inv[k][a] for a in range(N) if inv[k][a]}; c=-sum(inv[k][a]*cst[a] for a in range(N))
        if c: d[-1]=c
        return d
    n=8; act=[]; x=0
    for i in range(n-1): x^=1<<(ord(w[i])-65); act.append(x)
    def prod(i,j):
        if i==0 and j==0: return {-1:Q(1)}
        k=idx(pe[j-1],4) if i==0 else idx(pe[i-1],4) if j==0 else idx(pe[i-1],pe[j-1])
        return {a:-c for a,c in eucl(k).items()}
    # gram in the halves x' = x/2 of the labels
    G=[[{z:(c if z<0 else 2*c) for z,c in prod(i,j).items()} for j in range(5)] for i in range(5)]
    assert all(c.denominator==1 for r in G for d in r for c in d.values()),'gram not integral'
    G=[[{z:int(c) for z,c in d.items()} for d in r] for r in G]
    def lineno(q,e):
        for a in range(n0):
            if all(D[a][idx(i,j)]==q[i]*q[j]*(1 if i==j else 2) for i in range(4) for j in range(i,4)) and all(D[a][idx(i,4)]==2*q[i]*e for i in range(4)): return a
        raise Exception('line')
    def host(a):
        q=[0]*4
        for i in range(4):
            if a>>i&1: q[pe[i]]=1
        return q
    li=[lineno(host(a),1) for a in act]; ph=[lineno([int(i==j) for j in range(4)],0) for i in range(4)]
    base=[0]*N
    for a in li: base[a]+=1
    for a in ph: base[a]+=1
    T=2*n-1; NN=T+1; i0,seq=order.split(':'); i=int(i0); ln=0
    code=[]; env=[]; X,Y=4,5; FS=frozenset
    def I(*x): code.append(x); env.insert(0,object()); return env[0]
    R=lambda r: env.index(r)
    vec=lambda e:[(b,e[b]) for b in range(5) if e[b]]
    slotvec=lambda s: vec([1]+[act[s]>>z&1 for z in range(4)]); pvec=vec([1,0,0,0,0])
    def pr(e,q,g,left): return None if e is None else (I('vec',R(e[0]),left,min(g,12),q),e[1])
    def op(e,q,isopen,g,left):
        if e is None: return None
        assert (q in e[1])==isopen
        return (I('cls' if isopen else 'opn',R(e[0]),left,min(g,12),q),e[1]-{q} if isopen else e[1]|{q})
    def ren(e,up):
        if e is None: return None
        a,b=(X,Y) if up else (Y,X); return (I('ren',R(e[0]),a,b),(e[1]-{a})|{b})
    def add(a,b):
        if a is None: return b
        if b is None: return a
        assert a[1]==b[1]; return (I('add',R(a[0]),R(b[0])),a[1])
    def lin(e,c):
        if e is None or not any(c): return None
        return e if c==[1] else (I('lin',R(e[0]),c),e[1])
    def sub(e,s): return None if e is None else (I('div',R(e[0]),li[s]),e[1])
    def Am(e,g,left): return pr(e,pvec,g,left)
    def P2(e,ox,oy,g,left):
        if e is None: return None
        b=Am(e,g+3,left); f1,f2=(X,Y) if left else (Y,X); o={X:ox,Y:oy}
        c=op(op(b,f1,o[f1],g+2,left),f2,o[f2],g+1,left); d=op(op(b,f2,o[f2],g+2,left),f1,o[f1],g+1,left)
        return Am(add(c,lin(d,[-1])),g,left)
    def P1(e,ox,g,left):
        if e is None: return None
        # one line is doubled here, two in P2: the factor 2 makes the inverses of the halves of the labels a common factor 4
        a=Am(e,g+1,left); b=lin(op(e,X,ox,g+1,left),[-8,4]); b=add(b,op(lin(a,[0,8,-4]),X,ox,g+1,left))
        return add(Am(b,g,left),op(lin(a,[-8,4]),X,ox,g,left))
    dead=set()
    def keep(st):
        k={e[0] for e in st if e}
        for z in list(env):
            if z not in k and z not in dead: code.append(('drop',env.index(z))); dead.add(z)
    env.insert(0,object()); S=[(env[0],FS()),None,None,None]
    inn=lambda t:(t-i)%NN<ln
    for q,ch in enumerate(seq):
        hp=inn(T); r=(i+ln)%NN; l=(i+NN-1)%NN; free=[z for z in range(T) if not inn(z)]
        if ch=='B':
            g=len([z for z in free if z not in (l,r)]); y=ord(w[r//2])-65; assert w[r//2]==w[l//2]
            S=[None if e is None else (I('dia',R(e[0]),min(12,g+(2*m if hp else 8-2*m)),y),e[1]) for e,m in zip(S,(0,1,2,1))]; i=l; ln+=2
        else:
            left=ch=='L'; t=l if left else r; g=len([z for z in free if z!=t]); s_=t//2
            rest=[WT[z//2] for z in free if z%2 and z!=t]; more=len(rest)>0; morew=any(rest); mk=any(inK(z//2) for z in free if z%2 and z!=t)
            if t==T:
                z0=add(P2(S[2],True,True,g,left),P1(S[3] if rest0 else None,True,g,left)); z=[z0,None,None,None]
                if more:
                    for k in (1,3):
                        if S[k] is None or not (morew if k==1 else mk): continue
                        z[k]=ren(P2(S[k],True,False,g+2,left),0) if left else P2(ren(S[k],1),False,True,g+2,left)
                    if S[0] is not None: z[1]=add(z[1],P1(S[0] if rest0 and morew else None,False,g+2,left)); z[2]=P2(S[0] if mk else None,False,False,g+4,left)
                S=z
            elif t%2==0:
                x=ord(w[t//2])-65; S=[op(e,x,e is not None and x in e[1],g+(2*m if hp else 8-2*m),left) for e,m in zip(S,(0,1,2,1))]
            elif hp:
                v=slotvec(s_); r2=pr(S[2],v,g+4,left); t1=op(r2,Y if left else X,True,g+3,left)
                if not left: t1=ren(t1,0)
                t1=sub(t1,s_); r3=pr(add(lin(t1,[WT[s_]]),S[3]),v,g+2,left); r1=pr(add(t1 if inK(s_) else None,S[1]),v,g+2,left)
                r0=pr(add(sub(op(add(lin(r1,[WT[s_]]),r3 if inK(s_) else None),X,True,g+1,left),s_),S[0]),v,g,left)
                S=[r0,r1 if morew else None,r2 if morew and mk else None,r3 if mk else None]
            else:
                v=slotvec(s_); r0=pr(S[0],v,g+8,left); t1=sub(op(r0,X,False,g+7,left),s_); r1=pr(add(t1 if inK(s_) else None,S[1]),v,g+6,left); r3=pr(add(lin(t1,[WT[s_]]),S[3]),v,g+6,left)
                u=add(lin(r1,[WT[s_]]),r3 if inK(s_) else None); u=op(ren(u,1),X,False,g+5,left) if left else op(u,Y,False,g+5,left)
                r2=pr(add(sub(u,s_),S[2]),v,g+4,left); S=[r0 if more else None,r1 if morew else None,r2,r3 if rest0 or mk else None]
            if left: i=l
            ln+=1
        keep(S); s.stage.append((len(code),[None if e is None else env.index(e[0]) for e in S]))
    s.code=code; s.G=G; s.N=N; s.li=li; s.ph=ph; s.act=act; s.word=w; s.base=base; s.WT=WT
    # target: 32 * result, exponents of x without the common factor: result = sum c d^m prod x^(1[line]+1[ph]-e)
    if target:
        tgt=defaultdict(int); have={int(j[3]) for j in ids}; assert all(q in have or WT[q]==0 for q in range(7))
        for j in ids:
            if WT[int(j[3])]==0: continue
            for l in open(H+'traces/D%04d.d'%int(j[0])):
                l=list(map(int,l.split())); e=tuple(base[a]-l[2+a] for a in range(N)); k=l[2+N]
                for r in range(k): tgt[(e,l[3+N+3*r])]+=WT[int(j[3])]*l[5+N+3*r]
        s.tgt={k:c for k,c in tgt.items() if c}
    return s
# ---- the program on codes
def pas(s,c,i): return bin(c&((1<<i)-1)).count('1') if s else bin((c&2047)>>(i+1)).count('1')
grade=lambda c: bin(c&2047).count('1')
dig=lambda q,c: c>>(11+4*q)&15
def ops(code,G,start,ring,after=None):
    """ring: zero-free dict-of-values interpreter: ring.mul(x,('pair',v,j)|('num',k)|('dim',m)|('inv',z)|('poly',c)), ring.add, ring.neg"""
    env=[{0:start}]; mulp,add,neg=ring.pair,ring.add,ring.neg
    def put(o,c,x):
        if x is None: return
        o[c]=add(o[c],x) if c in o else x
    def new(o,s,i,c,x,sg=0):
        if c>>i&1: return
        put(o,c+(1<<i),neg(x) if (pas(s,c,i)+sg)&1 else x)
    def tag(o,s,j,y,c,x,sg=0):
        if not c>>j&1: return
        put(o,c+y-(1<<j),neg(x) if (pas(s,c,j)+sg)&1 else x)
    def vec(o,s,v,c,x):
        for i,e in v: new(o,s,i,c,x,e<0)
        for j in range(5):
            if c>>j&1:
                y=mulp(x,v,j)
                if y is not None: put(o,c-(1<<j),neg(y) if pas(s,c,j)&1 else y)
        for q in range(6):
            if c>>(5+q)&1:
                for i,e in v: tag(o,s,5+q,(i+1)<<(11+4*q),c,x,e<0)
    def opn(o,s,q,c,x):
        new(o,s,5+q,c,x)
        for i in range(5): tag(o,s,i,(i+1)<<(11+4*q),c,x)
        for r in range(6): tag(o,s,5+r,((8+r)<<(11+4*q))+((8+q)<<(11+4*r)),c,x)
    for a in code:
        k=a[0]
        if k=='drop': env[a[1]]={}; continue
        e=env[a[1]]; o={}
        if k=='vec':
            for c,x in e.items(): put(o,c,x); vec(o,a[2],a[4],c,x)
            g=a[3]
        elif k=='opn':
            for c,x in e.items(): opn(o,a[2],a[4],c,x)
            g=a[3]
        elif k=='cls':
            s,g,q=a[2:]
            for c,x in e.items():
                if c>>(5+q)&1:
                    y=ring.dim(x,grade(c)-1); put(o,c-(1<<(5+q)),neg(y) if pas(s,c,5+q)&1 else y)
                else:
                    t=dig(q,c)
                    if t<=5: vec(o,s,[(t-1,1)],c-(t<<(11+4*q)),x)
                    else: opn(o,s,t-8,c-(t<<(11+4*q))-((8+q)<<(11+4*(t-8))),x)
        elif k=='dia':
            g=a[2]
            for c,x in e.items(): y=ring.dim(x,2*grade(c)); put(o,c,neg(y) if grade(c)&1 else y)
        elif k=='lin': o={c:ring.poly(x,a[2]) for c,x in e.items()}; g=12
        elif k=='add':
            o=dict(e); g=12
            for c,x in env[a[2]].items(): put(o,c,x)
        elif k=='div': o={c:ring.inv(x,a[2]) for c,x in e.items()}; g=12
        elif k=='ren':
            p,q=a[2:]; g=12
            for c,x in e.items():
                if c>>(5+p)&1: c2=c+(1<<(5+q))-(1<<(5+p))
                else:
                    t=dig(p,c); c2=c+(t<<(11+4*q))-(t<<(11+4*p))
                    if t>5: c2+=((8+q)-(8+p))<<(11+4*(t-8))
                put(o,c2,x)
        o={c:x for c,x in o.items() if grade(c)<=g and not ring.zero(x)}
        if after: o=after(o)
        env.insert(0,o)
    return env
