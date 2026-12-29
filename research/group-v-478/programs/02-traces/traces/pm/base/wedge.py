"""count with the PROVED instructions (gen4.ops = LineTrace.exec), scalar products as variables, transfer index AA open to the end.
prog3: X = no kick (outer factor with the open index AA behind E), Y = kick done.  End: X has only codes digit(AA)=i+1, blade empty -> w.p_i"""
import sys,math,collections,random,time
sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/ideas/check-count/arr'))
from arr import *
VAR={}
for i in range(5):
    for j in range(i,5):
        if (i,j)!=(0,0): VAR[i,j]=VAR[j,i]=len(VAR) if (i,j) not in VAR else VAR[i,j]
VAR={}; k=0
for i in range(5):
    for j in range(i,5):
        if i==j==0: continue
        VAR[i,j]=VAR[j,i]=k; k+=1
assert k==14
class GRing:
    """polynomials in the 14 scalar products {key: value}, d at a random point"""
    def __init__(s,seed=5): rnd=random.Random(seed); s.d=rnd.randrange(2,PR); s.n=0
    def row(s,v,j):
        r=[]
        for i,e in v: r.append((0,e%PR) if i==j==0 else (1<<(4*VAR[i,j]),e%PR))
        return r
    def pair(s,x,v,j):
        o={}
        for h,c in s.row(v,j):
            for k,y in x.items(): o[k+h]=(o.get(k+h,0)+y*c)%PR
        return o
    def add(s,a,b):
        o=dict(a)
        for k,y in b.items(): o[k]=(o.get(k,0)+y)%PR
        return o
    def neg(s,a): return {k:-y%PR for k,y in a.items()}
    def dim(s,x,m): return {k:y*(s.d-m)%PR for k,y in x.items()}
    def poly(s,x,c): c=sum(a*pow(s.d,i,PR) for i,a in enumerate(c))%PR; return {k:y*c%PR for k,y in x.items()}
    def zero(s,x):
        for k in [k for k,y in x.items() if not y]: del x[k]
        return not x
def prog3(J,g,start,rv=0,m=1):
    it=items(J,g,rv); n=len(it); seq=it[start:]+it[:start]; code=[]; env=[object()]; dead=set()
    def I(*x): code.append(x); env.insert(0,object()); return env[0]
    R=lambda r: env.index(r)
    vec=lambda e:tuple((b,e[b]) for b in range(5) if e[b]); lv=lambda s:vec([1]+[J.act[s]>>z&1 for z in range(4)]); P=vec([1,0,0,0,0])
    def pr(e,v,gr): return None if e is None else (I('vec',R(e[0]),0,min(12,gr),v),e[1])
    def op(e,q,gr):
        if e is None: return None
        c=q in e[1]; return (I('cls' if c else 'opn',R(e[0]),0,min(12,gr),q),e[1]^{q})
    def add(a,b):
        if a is None: return b
        if b is None: return a
        assert a[1]==b[1],(a,b); return (I('add',R(a[0]),R(b[0])),a[1])
    def lin(e,c): return None if e is None else e if list(c)==[1] else (I('lin',R(e[0]),list(c)),e[1])
    def keep(st):
        k={e[0] for e in st if e}
        for z in list(env):
            if z not in k and z not in dead: code.append(('drop',env.index(z))); dead.add(z)
    X=(env[0],frozenset()); Y=None; mup=it.index(('i',MU)); stages=[]
    ls=(-1)**(len(J.word)+1-1); ph=1; er=ls*ph*m; esg=1 if not rv else -1
    def sgn(pos): return -ls*ph*m*(-1 if ((pos>mup) if not rv else (pos<mup)) else 1)
    for j,z in enumerate(seq):
        rest=seq[j+1:]; r=len(rest)+(3 if ('E',) in rest else 0); befE=('E',) in rest; rx=ry=r+1 if befE else r
        if z[0]=='E':
            HX=pr(X,P,r+4); b=op(HX,MU,r+3)
            u=add(lin(op(X,MU,r+4),[-8*er,4*er]),lin(b,[0,8*er,-4*er]))
            if Y is not None: HY=pr(Y,P,r+3); u=add(add(u,lin(op(op(HY,AA,r+2),MU,r+1),[esg])),lin(op(op(HY,MU,r+2),AA,r+1),[-esg]))
            Y2=add(pr(u,P,r),lin(b,[-8*er,4*er]))
            X2=pr(add(lin(op(op(HX,AA,r+2),MU,r+1),[esg]),lin(op(b,AA,r+1),[-esg])),P,r)
            X,Y=X2,Y2
        elif z[0]=='i': X=op(X,z[1],rx); Y=op(Y,z[1],ry)
        else:
            i=z[1]; v=lv(i); pos=(j+start)%n; Y1=pr(Y,v,ry); Y=add(Y1,lin(op(X,AA,ry),[2*sgn(pos)])); X=pr(X,v,rx)
        keep([X,Y]); stages.append((z,len(code)))
    J.code=code; J.stages=stages; J.end=[env.index(e[0]) for e in (X,Y)]; J.nE=seq.index(('E',)); J.seq=seq; J.sgn=sgn; J.lv=lv; return J
def count(J,g,start,rv):
    prog3(J,g,start,rv); r=GRing(); st=collections.Counter()
    # elementary products counted by hand from the rules
    def after(o): st['ent']+=sum(len(x) for x in o.values()); st['codes']+=len(o); return o
    env=gen4.ops(J.code,None,{0:1},r,after)
    X,Y=env[J.end[0]],env[J.end[1]]
    return st,X,Y,r
def value(J,g,X,Y,r):
    """compare with the target at a random point of the labels"""
    from val import target_value
    R=Ring(J,range(14)); R.d=r.d; tv=target_value(J,R)*R.x[J.li[g]]%PR
    G=lambda i,j: sum(c*(R.x[z] if z>=0 else 1) for z,c in J.G[i][j].items())%PR
    ev=lambda p: sum(c*math.prod(pow(G(*ij),k>>(4*v)&15,PR) for ij,v in VAR.items() if ij[0]<=ij[1])%PR for k,c in p.items())%PR
    w=[0]*5; n=len(J.seq)
    for j,z in enumerate(J.seq):
        if z[0]=='p':
            c=2*J.sgn((j+J.start)%n)*pow(R.x[J.li[z[1]]],-1,PR)
            for b,e in J.lv(z[1]): w[b]=(w[b]+c*e)%PR
    s=ev(Y.get(0,{}))
    for c,p in X.items():
        t=c>>(11+4*AA)&15; assert c==t<<(11+4*AA) and 1<=t<=5,(bin(c)); s+=ev(p)*sum(w[y]*G(y,t-1) for y in range(5))
    k=s*pow(tv,-1,PR)%PR; return min(k,k-PR,key=abs)
if __name__=='__main__':
    for a in sys.argv[1:]:
        w,g,s,rv=a.split(':'); g=int(g); rng=range(19) if s=='*' else [int(s)]; rvs=(0,1) if rv=='*' else [int(rv)]
        for v in rvs:
            for s in rng:
                J=job(w,g); t=time.time(); J.start=s; st,X,Y,r=count(J,g,s,v)
                print(a,'start',s,'rv',v,dict(st),'end codes',len(X),set(Y),'terms',sum(map(len,X.values()))+len(Y.get(0,{})),'value/target',value(J,g,X,Y,r),'%.0f s'%(time.time()-t),flush=True)
