"""arr2.py: kicks without a doubled line:  (1+l) a (1+l) / D = a + (2 l_a / D)(1+l).
Part A: the line is replaced by the index a.  Part B: a = l_i at the outer factor, with 2/D_i, as words P (1+l) mu P - P mu (1+l) P."""
from arr import *
import arr
SA=SB=1
MARK=False
def prog2(J,g,start,rv=0,m=1):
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
    def div(e,s): return None if e is None else (I('div',R(e[0]),J.li[s]),e[1])
    def mark(e,b): return (I('div',R(e[0]),100+b),e[1])
    def keep(st):
        k={e[0] for e in st if e}
        for z in list(env):
            if z not in k and z not in dead: code.append(('drop',env.index(z))); dead.add(z)
    X=(env[0],frozenset()); Y=None; mup=it.index(('i',MU)); stages=[]
    ls=(-1)**(len(J.word)+1-1); ph=1; er=ls*ph*m; esg=1 if not rv else -1
    def sgn(pos): return -ls*ph*m*(-1 if ((pos>mup) if not rv else (pos<mup)) else 1)
    lpos=[(k,z[1]) for k,z in enumerate(it) if z[0]=='p']
    for j,z in enumerate(seq):
        rest=seq[j+1:]; r=len(rest)+(3 if ('E',) in rest else 0)+(0); kicks=any(y[0]=='p' for y in rest); befE=('E',) in rest
        rk=r if not befE else r      # a kick replaces a line: no more letters; the outer index is counted with E
        if z[0]=='E':
            HX=pr(X,P,r+4); b=op(HX,MU,r+3)
            u=add(lin(op(X,MU,r+4),[-8*er,4*er]),lin(b,[0,8*er,-4*er]))
            W=None; V=None
            # Part B
            tot={}
            for k,i in lpos: tot[i]=tot.get(i,0)+2*SB*sgn(k)
            if MARK:
                for bb in range(1,5): ee=((bb,1),); W=add(W,mark(pr(HX,ee,r+2),bb)); V=add(V,lin(mark(pr(b,ee,r+1),bb),[-1]))
                tot={}
            for i,c in tot.items():
                if c==0: continue
                W=add(W,lin(div(pr(HX,lv(i),r+2),i),[c*esg])); V=add(V,lin(div(pr(b,lv(i),r+1),i),[-c*esg]))
            u=add(u,add(op(W,MU,r+1),V))
            if Y is not None: HY=pr(Y,P,r+3); u=add(add(u,lin(op(op(HY,AA,r+2),MU,r+1),[esg])),lin(op(op(HY,MU,r+2),AA,r+1),[-esg]))
            Y2=add(pr(u,P,r),lin(b,[-8*er,4*er]))
            X2=pr(add(lin(op(op(HX,AA,r+3),MU,r+2),[esg]),lin(op(b,AA,r+2),[-esg])),P,r+1) if kicks else None
            X,Y=X2,Y2
        elif z[0]=='i': X=op(X,z[1],r+(0 if befE else 1)) if X is not None else None; Y=op(Y,z[1],r+(1 if befE else 0))
        else:
            i=z[1]; v=lv(i); pos=(j+start)%n; Y1=pr(Y,v,r+(1 if befE else 0))
            Y=add(Y1,lin(op(X,AA,r+(1 if befE else 0)),[SA*2*sgn(pos)])); X=pr(X,v,r+(0 if befE else 1)) if kicks or befE else None
        keep([X,Y]); stages.append((z,len(code)))
    J.code=code; J.stages=stages; return J
if __name__=='__main__':
    import time
    w,g=sys.argv[1].split(':'); g=int(g); J=job(w,g); pk=[int(x) for x in sys.argv[2].split(',')]
    tgt=None
    for rv in (0,1):
        for st in ([int(x) for x in sys.argv[3].split(',')] if len(sys.argv)>3 else range(19)):
            prog2(J,g,st,rv); t=time.time(); c=cost(J,pk); print(rv,st,'ins',len(J.code),'entry ops',c[0],'entries',c[1],'final',{k:len(x) for k,x in c[3].items()},'%.1f'%(time.time()-t),flush=True)
