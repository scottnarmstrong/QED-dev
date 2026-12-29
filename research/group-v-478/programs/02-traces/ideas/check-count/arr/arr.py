"""arr.py: the pass from ONE side, with a turned word, as a program for the proved machine (QED/FourLoop/LineTrace).
prog(J,g,start,rv): code of one place g of the probe; start = index of the first item in E i0 l0 i1 l1 .. (line g twice with the probe between); rv: word read backwards"""
import sys,random,collections
sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/src'))
import gen4,gen5
MU,AA=0,1
def job(w,g,m=1):
    wt=['0']*7; wt[g]=str(m); return gen4.job(w,'0:',''.join(wt)) if 0 else gen4.job(w,'0:',''.join(wt))
def items(J,g,rv):
    # points 0..7 (photons), lines 0..6; the word of Lean begins at the outgoing end = the last point
    it=[('E',)]
    P=list(range(8)); L=list(range(7))
    if not rv: P=P[::-1]; L=L[::-1]          # order of Lean: E, last point, last line, ...
    for k in range(8):
        it.append(('i',2+ord(J.word[P[k]])-65))
        if k<7:
            it.append(('p',L[k]))
            if L[k]==g: it+=[('i',MU),('p',L[k])]
    return it
def prog(J,g,start,rv=0,m=1):
    it=items(J,g,rv); n=len(it); seq=it[start:]+it[:start]; code=[]; env=[object()]; dead=set()
    def I(*x): code.append(x); env.insert(0,object()); return env[0]
    R=lambda r: env.index(r)
    vec=lambda e:tuple((b,e[b]) for b in range(5) if e[b]); lv=lambda s:vec([1]+[J.act[s]>>z&1 for z in range(4)]); P=vec([1,0,0,0,0])
    # state: (register, set of open indices)
    def pr(e,v,gr): return None if e is None else (I('vec',R(e[0]),0,min(12,gr),v),e[1])
    def op(e,q,gr):
        if e is None: return None
        c=q in e[1]; return (I('cls' if c else 'opn',R(e[0]),0,min(12,gr),q),e[1]^{q})
    def add(a,b):
        if a is None: return b
        if b is None: return a
        assert a[1]==b[1],(a,b); return (I('add',R(a[0]),R(b[0])),a[1])
    def lin(e,c): return None if e is None else e if list(c)==[1] else (I('lin',R(e[0]),list(c)),e[1])
    def div(e,s): return None if e is None else (I('div',R(e[0]),J.li[s]),e[1])
    def keep(st):
        k={e[0] for e in st if e}
        for z in list(env):
            if z not in k and z not in dead: code.append(('drop',env.index(z))); dead.add(z)
    X=(env[0],frozenset()); Y=None; nE=seq.index(('E',)); mup=it.index(('i',MU)); stages=[]
    # signs: rest m*lineSign*photonSign, kick with one line more: opposite sign; + if the probe is among the points before the kick
    ls=(-1)**(len(J.word)+1-1); ph=(-1)**4; er=ls*ph*m; esg=1 if not rv else -1   # E = P a mu P - P mu a P in the order of Lean
    for j,z in enumerate(seq):
        rest=seq[j+1:]; r=len(rest)+(3 if ('E',) in rest else 0); rk=r+2         # letters that remain
        kicks=any(y[0]=='p' for y in rest)
        if z[0]=='E':
            HX=pr(X,P,r+5); b=op(HX,MU,r+4)
            u=add(lin(op(X,MU,r+4),[-8*er,4*er]),lin(b,[0,8*er,-4*er]))
            if Y is not None: HY=pr(Y,P,r+3); u=add(add(u,lin(op(op(HY,AA,r+2),MU,r+1),[esg])),lin(op(op(HY,MU,r+2),AA,r+1),[-esg]))
            Y2=add(pr(u,P,r),lin(b,[-8*er,4*er]))
            X2=pr(add(lin(op(op(HX,AA,rk+2),MU,rk+1),[esg]),lin(op(b,AA,rk+1),[-esg])),P,rk) if kicks else None
            X,Y=X2,Y2
        elif z[0]=='i': X=op(X,z[1],rk) if kicks else None; Y=op(Y,z[1],r)
        else:
            i=z[1]; v=lv(i); X1=pr(X,v,rk)
            pos=(j+start)%n                      # place in the word of Lean order (not rv: outgoing end first): points before the kick are to the right
            before=(pos>mup) if not rv else (pos<mup)   # True: the kick lies before the probe along the arrow
            sg=-ls*ph*m*(-1 if before else 1)
            Y=pr(add(Y,lin(div(op(X1,AA,r+1),i),[sg])),v,r); X=X1 if kicks else None
        keep([X,Y]); stages.append((z,len(code)))
    J.code=code; J.stages=stages; return J
# ---- the words of the terms, as in Frames.lean
def terms(J,g,m=1):
    pt=[('ph',ord(c)-65) for c in J.word]; pt=pt[:g+1]+[('probe',)]+pt[g+1:]
    act=lambda v,e:tuple([(0,1)]+[(i+1,1) for i in range(4) if v[:e+1].count(('ph',i))==1])
    num={tuple([(0,1)]+[(i+1,1) for i in range(4) if a>>i&1]):n for a,n in zip(J.act,J.li)}
    def word(v):
        o=[]
        for k,x in enumerate(v):
            o.append(([('L',act(v,k))] if k+1<len(v) else [])+[('I',2+x[1]) if x[0]=='ph' else ('I',0) if x[0]=='probe' else ('I',1)])
        return tuple(sum(o[::-1],[]))
    ls=lambda v:(-1)**(len(v)-1); nos=lambda v:tuple(num[act(v,e)] for e in range(len(v)-1)); PH=(-1)**4; P=('L',((0,1),)); mu=('I',0); al=('I',1); o=[]
    q=ls(pt)*PH*m; w=word(pt); o+=[((-8*q,4*q),nos(pt),(mu,P)+w),((-8*q,4*q),nos(pt),(P,mu)+w),((0,8*q,-4*q),nos(pt),(P,mu,P)+w)]
    for e in range(len(pt)-1):
        v=pt[:e+1]+[('kick',)]+pt[e+1:]; q=(m if ('probe',) in pt[:e+1] else -m)*ls(v)*PH; w=word(v)
        o+=[((q,),nos(v),(P,al,mu,P)+w),((-q,),nos(v),(P,mu,al,P)+w)]
    return o
def canon(w):
    best=None
    for u in (w,w[::-1]):
        for k in range(len(u)):
            t=u[k:]+u[:k]; nm={}; s=tuple(z if z[0]=='L' else ('I',nm.setdefault(z[1],len(nm))) for z in t)
            if best is None or s<best: best=s
    return best
def mulc(cs):
    r=[1]
    for c in cs:
        n=[0]*(len(r)+len(c)-1)
        for a,x in enumerate(r):
            for b,y in enumerate(c): n[a+b]+=x*y
        r=n
    while r and r[-1]==0: r.pop()
    return tuple(r)
def check(J,places):
    A=collections.Counter(); B=collections.Counter()
    for c,d,q,w in gen5.words(J): A[mulc(c),tuple(sorted(tuple(d)+tuple(J.li))),canon(w)]+=1
    for m,g in places:
        for c,d,w in terms(J,g,m): B[mulc([c]),tuple(sorted(d)),canon(w)]+=1
    return A==B,sum(A.values()),sum(B.values()),A,B
# ---- counting: keys = exponents of the labels that are not packed, the rest at a random point modulo a prime
PR=(1<<61)-1
class Ring:
    def __init__(s,J,pack):
        rnd=random.Random(5); s.x=[rnd.randrange(2,PR) for _ in range(J.N)]; s.d=rnd.randrange(2,PR); s.pk=set(pack); s.J=J; s.n=0; s.t=0; s.vj={}
        s.G=[[[((1<<(4*z)) if z>=0 and z not in s.pk else 0, c*(s.x[z] if z in s.pk else 1)%PR) for z,c in d.items()] for d in r] for r in J.G]
    def row(s,v,j):
        k=(tuple(v),j)
        if k not in s.vj:
            o={}
            for i,e in v:
                for h,c in s.G[i][j]: o[h]=(o.get(h,0)+e*c)%PR
            s.vj[k]=[(h,c) for h,c in o.items() if c]
        return s.vj[k]
    def pair(s,x,v,j):
        r=s.row(v,j)
        if not r: return None
        o={}
        for h,c in r:
            s.n+=len(x)
            for k,y in x.items(): o[k+h]=(o.get(k+h,0)+y*c)%PR
        return o
    def add(s,a,b):
        s.n+=len(b); o=dict(a)
        for k,y in b.items(): o[k]=(o.get(k,0)+y)%PR
        return o
    def neg(s,a): return {k:-y%PR for k,y in a.items()}
    def dim(s,x,m): s.n+=len(x); return {k:y*(s.d-m)%PR for k,y in x.items()}
    def inv(s,x,z):
        s.n+=len(x)
        if z in s.pk: c=pow(s.x[z],-1,PR); return {k:y*c%PR for k,y in x.items()}
        return {k-(1<<(4*z)):y for k,y in x.items()}
    def poly(s,x,c): s.n+=len(x); c=sum(a*pow(s.d,i,PR) for i,a in enumerate(c))%PR; return {k:y*c%PR for k,y in x.items()}
    def zero(s,x):
        for k in [k for k,y in x.items() if not y]: del x[k]
        return not x
def cost(J,pack,last=False):
    r=Ring(J,pack); tot=[0]; sz=[]
    k0=sum(8<<(4*z) for z in range(J.N) if z not in r.pk)
    def after(o):
        e=sum(len(x) for x in o.values()); tot[0]+=e; sz.append((len(o),e,r.n)); return o
    env=gen4.ops(J.code,J.G,{k0:1},r,after); return r.n,tot[0],sz,env[0]
def greedy(J,kmax=5,allowed=None):
    pk=[]; best=[cost(J,pk)[0]]
    for _ in range(kmax):
        c,z=min((cost(J,pk+[z])[0],z) for z in range(J.N) if z not in pk); pk.append(z); best.append(c)
    return pk,best
if __name__=='__main__':
    import time
    w,g=sys.argv[1].split(':'); g=int(g); J=job(w,g)
    for rv in (0,1):
        for st in range(19):
            prog(J,g,st,rv); ok=check(J,[(1,g)]) if st in (0,5,12) else (None,)
            t=time.time(); c=cost(J,[8,2,1] if len(sys.argv)<3 else [int(x) for x in sys.argv[2].split(',')]); print(rv,st,ok[:3],'ins',len(J.code),'entry ops',c[0],'entries',c[1],'final',len(c[3]),'%.1f'%(time.time()-t),flush=True)
