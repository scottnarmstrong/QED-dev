"""facgen.py: packed runs of the factors of the counterterm products, one run for each line of a factor (list factors.txt).
Pauli: two chains and the transfer, as for the whole words; charge: one chain, the step at the vertex has two terms (outer line, minus one); mass: one chain.
Every factor (sum of its lines) is compared with the independent traces plans/v/fourloop/w/ct.tr.
facgen.py check ROW...    : numbers only      facgen.py file OUT.lean NS ROW:LINE... : a file with these runs"""
import sys,re,math,time,collections,io; sys.dont_write_bytecode=True; PM=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm/'); sys.path.insert(0,PM)
from fractions import Fraction as Fr
import textgen4 as tg, lab2, labgen, genf, facmap
from textgen4 import File,wrap
from lab2 import *
HD=open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/wt/packed-runs/QED/FourLoop/GroupV/TraceLabels/HostData.lean')).read()
def host(k):
    s=HD[HD.index('namespace Host%d\n'%k):]; M=eval(re.search(r'products : [^=]*:= (\[.*?\]\]\])',s,re.S)[1]); N={tuple(a):b for a,b in eval(re.search(r'def num [^=]*:= \((\[.*?\)\])\.lookup',s,re.S)[1])}
    return [[{v-1:c for v,c in x} for x in r] for r in M],N
class Line: pass
def line(kind,h,pts,nos):
    J=Line(); J.kind=kind; J.points=pts; J.word=pts; J.G,num=host(h); v=0; J.act=[]; J.li=[]
    for c in pts[:-1]:
        if c.isdigit(): v^=1<<int(c)
        J.act.append(v); J.li.append(num[((0,1),)+tuple((i+1,1) for i in range(4) if v>>i&1)])
    assert J.li==nos and v^(1<<int(pts[-1]))==0,(pts,J.li,nos); ph={c for c in pts if c.isdigit()}; assert all(pts.count(c)==2 for c in ph) and pts.count('*')==(kind!='mass')
    J.sign=(-1)**(len(pts)-1)*(-1)**len(ph); return J
def items(J,rv):
    N=len(J.points); P=list(range(N)); it=[('E',)] if J.kind=='pauli' else [('P',)]
    if not rv: P=P[::-1]
    for a,k in enumerate(P):
        c=J.points[k]
        if c=='*': it.append(('i',MU) if J.kind=='pauli' else ('s',))
        elif c!='o': it.append(('i',2+int(c)))
        if a<N-1: it.append(('p',k-1 if not rv else k))
    return it
def signed(A,s):
    st=A.step       # the sign stands in the first step, at the register 0
    A.step=lambda terms,need,g: st([([x*s for x in cs],ins,r,z) if r==0 else (cs,ins,r,z) for cs,ins,r,z in terms],need,g); return A
def build(J,start,rv,A=None):
    it=items(J,rv); n=len(it); seq=it[start:]+it[:start]; lv=lambda s:tuple((b,e) for b,e in enumerate([1]+[J.act[s]>>z&1 for z in range(4)]) if e); P=((0,1),)
    A=signed(A or genf.G(),J.sign); A.chk=False; A.regs.append([(0,[(0,1)])]); J.seq=seq; J.lv=lv; J.start=start; X=0; ox=set(); op=lambda q,o:('cls' if q in o else 'opn',q)
    if not hasattr(A,'cuts'): A.cuts=[]
    if J.kind!='pauli':
        J.sgn=lambda pos:0
        for j,z in enumerate(seq):
            nx=(seq[j+1][1],) if j+1<n and seq[j+1][0]=='i' and (seq[j+1][1] in ox)!=(z==seq[j+1]) else (); r=n-1-j
            if z[0]=='s': X=A.step([([1],('vec',P),X,0),([-1],('id',),X,0)],nx,r); continue
            if z[0]=='i': o=op(z[1],ox); ox^={z[1]}
            else: o=('vec',P if z[0]=='P' else lv(z[1]))
            X=A.step([([1],o,X,0)],nx,r)
        return A,None,X
    mup=it.index(('i',MU)); esg=1 if not rv else -1; sgn=lambda pos:1 if ((pos>mup) if not rv else (pos<mup)) else -1
    Y=None; nE=seq.index(('E',))
    def nxt(j,isX):
        if j+1>=n: return (AA,) if isX else ()
        z=seq[j+1]
        if z[0]=='i': return (z[1],) if z[1] in ox else ()
        if z[0]=='E': return tuple(q for q in ((MU,) if isX else (MU,AA)) if q in ox or q==AA)
        return (AA,) if isX and j+1>nE else ()
    for j,z in enumerate(seq):
        r=n-1-j+(4 if ('E',) in seq[j+1:] else 0)
        if z[0]=='E':
            c0=[-8,4]; c1=[0,8,-4]; mu=op(MU,ox); amu=(MU,) if MU in ox else ()
            HX=A.step([([1],('vec',P),X,0)],amu,r+4); b=A.step([([1],mu,HX,0)],(),r+3); U=[(c0,mu,X,0),(c1,('id',),b,0)]
            if Y is not None:
                HY=A.step([([1],('vec',P),Y,0)],(AA,)+amu,r+3); t1=A.step([([1],('cls',AA),HY,0)],amu,r+2); t2=A.step([([1],mu,HY,0)],(AA,),r+2); U+=[([esg],mu,t1,0),([-esg],('cls',AA),t2,0)]
            u=A.step(U,(),r+1); t3=A.step([([1],('opn',AA),HX,0)],amu,r+2); x=A.step([([esg],mu,t3,0),([-esg],('opn',AA),b,0)],(),r+1); ox^={MU}
            Y=A.step([([1],('vec',P),u,0),(c0,('id',),b,0)],nxt(j,0),r); X=A.step([([1],('vec',P),x,0)],nxt(j,1),r)
        elif z[0]=='i':
            o=op(z[1],ox); ox^={z[1]}; Y=A.step([([1],o,Y,0)],nxt(j,0),r) if Y is not None else None; X=A.step([([1],o,X,0)],nxt(j,1),r)
        else:
            pos=(j+start)%n; v=('vec',lv(z[1])); Y=A.step([([1],v,Y,0),([2*sgn(pos)],('cls' if j>nE else 'opn',AA),X,0)],nxt(j,0),r); X=A.step([([1],v,X,0)],nxt(j,1),r)
    J.sgn=sgn; return A,X,Y
class Worse(Exception): pass
class Cap(genf.G):
    """stops when the run has more lanes than the best one"""
    def __init__(s,cap): super().__init__(); s.cap=cap
    def step(s,*a):
        if s.st['m']>=s.cap: raise Worse()
        return super().step(*a)
def best(J):
    keep=genf.benes; genf.benes=lambda p:([0]*len(p),1); b=None
    for rv in (0,1):
        it=items(J,rv)
        for s in [s for s in range(len(it)-1,-1,-1) if it[s][0]!='p' or len(it)<9]:
            try: A,_,_=build(J,s,rv,Cap(b[0]) if b else None)
            except Worse: continue
            except AssertionError: raise
            except Exception as e: J.err=repr(e); continue
            if b is None or A.st['m']<b[0]: b=(A.st['m'],s,rv)
    genf.benes=keep; assert b,J.err; return b
class ex1:
    map=staticmethod(map)
def plain_labels(J,Yb,bdY,N):
    """labels2 for one closed register: without transfer"""
    A=LG(); F=form(J); unit=lambda m:sum((m>>(4*z)&15)<<(3*z) for z in range(14)); ex4=lambda k:sum((k>>(3*v)&7)<<(4*v) for v in range(14)); full=lambda bl:[((c<<EX)+k,x) for c,l in bl for k,x in l]
    Y=A.give(Yb,*bdY); N_=A.note={}; fk=full(Yb); mx=[max((k>>(3*v)&7 for k,_ in fk),default=0) for v in range(14)]; order=search([ex4(k) for k,_ in fk],F,N,ex1,random.Random(1))[1] if fk else []; order=[v for v in order if mx[v]]
    pos={}; p=0; mv=[]
    for v in order: pos[v]=p; mv.append(((1<<mx[v].bit_length())-1<<(3*v),EX+p-3*v)); p+=mx[v].bit_length()
    assert p<=35; r=A.relay(Y,mv); fm={v:((1<<mx[v].bit_length())-1)<<pos[v] for v in order}; S=A.mstep([(1,0,0,0,0,r)],fm[order[0]] if order else 0); FF=tuple((v,mx[v].bit_length()) for v in order); tl=('one',)
    N_[Y]=(('start',FF,tl),None); N_[r]=(('fld',0,FF,None,tl),[('lay',Y)]); N_[S]=(N_[r][0],[('all',r)])
    for i,v in enumerate(order):
        m=fm[v]; u=1<<pos[v]; nx=fm[order[i+1]] if i+1<len(order) else 0; R=None; top=(1<<mx[v].bit_length())-1
        for e in range(top,0,-1):
            T=[]; first=e>=mx[v]
            if R is not None: T+=[(c,m,e*u,u,unit(lm),R) for lm,c in F[v].items()]
            if first: T+=[(c,m,e*u,u,unit(lm),S) for lm,c in F[v].items()]
            if e<=mx[v]: T.append((1,m,(e-1)*u,0,0,S))
            us=([('mul',e,R)] if R is not None else [])+([('mul',e,S)] if first else [])+([('cop',e-1,S)] if e<=mx[v] else [])
            R=A.mstep(T,(m if e>1 else 0)|(nx if e==1 else 0)); N_[R]=(newF(pos[v],v,mx[v].bit_length(),FF[i+1:],tl,e-1),us)
        S=R
    keep=[(7<<(3*i),0) for i in range(14)]+[(7<<(3*i),EX-3*i) for i in range(14)]; rd=A.relay(S,keep); T=A.T=6; assert all(sum(k>>(3*i)&7 for i in range(14))<=T for k,_ in full(A.regs[rd]))
    r1=A.mstep([(1,0,0,0,0,rd)],127); U=A.mstep([(1<<(T-d),127,d,d,0,r1) for d in range(T+1)],0); N_[rd]=(('cnt',tl),[('layC',S)]); N_[r1]=(('cnt',tl),[('all',rd)]); N_[U]=(('lab',tl),[('wei',r1)])
    pos5=[5*i for i in range(8)]+[43+5*(i-8) for i in range(8,14)]; R5=A.relay(U,[(7<<(3*i),pos5[i]-3*i) for i in range(14)]); end=A.mstep([(1,0,0,0,0,R5)],0); N_[R5]=(('five',tl),[('lay5',U)]); N_[end]=(('fin',),[('fin',R5)])
    A.zero=None; A.ls=[]; A.W=[[] for _ in range(5)]; A.G=[[[(z+1 if z>=0 else 0,c) for z,c in J.G[min(i,j)][max(i,j)].items() if c] for j in range(5)] for i in range(5)]
    return A,(Y,None),end,set(),pos5,None,None
def run(J,ev=60,F=None,lim=1e7):
    m,s,rv=best(J); J.start=s; J.rv=rv; B,X,Y=build(J,s,rv); J.lanes=B.st['m']
    if X is None: A,starts,end,lines,pos5,*_=plain_labels(J,B.regs[Y],B.bd[Y],ev)
    else: A,starts,end,lines,pos5,*_=labels2(J,None,B.regs[Y],B.regs[X],B.bd[Y],B.bd[X],ev,ex1)
    J.lablanes=A.st['m']; kk=[k+(c<<EX) for c,l in A.regs[end] for k,_ in l]; assert all(k>>p&31<16 for k in kk for p in pos5) and all(k&(7<<40)==0 and k<1<<79 for k in kk)
    OFF=sum(1<<(B_*k+B_-1) for k in range(ND)); base=collections.Counter(J.li+[int(c) for c in {*J.points} if c.isdigit()]); val={}
    for c,l in A.regs[end]:
        for k,x in l:
            k+=c<<EX; e=tuple(base[i]-((k>>pos5[i]&31)-(i in lines)) for i in range(14)); y=x+OFF; val[e]=[(y>>(B_*i)&((1<<B_)-1))-(1<<(B_-1)) for i in range(7)]
    J.val=val; J.A=A; J.B=B; J.X=X; J.Y=Y; J.end=end; J.starts=starts; J.records=len(val); return J
def table():
    T=collections.defaultdict(list)
    for l in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/w/ct.tr')):
        x=l.split(); p=[int(y) for y in x[16:]]; T[int(x[0])].append((tuple(map(int,x[1:15])),p))
    return T
def check(R,T,js):
    """ratio (sum of the lines) / (independent trace), times 2^lines / (4 * 64)"""
    i=facmap.find(R)[0]; assert len({str(sorted(T[a])) for _,a in i})==1; i=i[0][1]; tot={}
    for J in js:
        for e,p in J.val.items(): q=tot.setdefault(e,[0]*7); q[:]=[a+b for a,b in zip(q,p)]
    tot={e:q for e,q in tot.items() if any(q)}; L={}
    for e,p in T[i]: p=p+[0]*(7-len(p)); assert not any(p[7:]); q=L.setdefault(e,[0]*7); L[e]=[a+sum(p[j]*math.comb(j,k)*4**(j-k) for j in range(k,7)) for k,a in enumerate(q)]
    L={e:q for e,q in L.items() if any(q)}
    if set(L)!=set(tot): return 'DIFFERENT labels',len(L),len(tot),sorted(set(L)-set(tot))[:2],sorted(set(tot)-set(L))[:2]
    r=set()
    for e in L:
        for a,b in zip(tot[e],L[e]):
            if (a==0)!=(b==0): return 'DIFFERENT coefficient',e
            if b: r.add(Fr(a,b))
    return 'ratio',[str(x*Fr(4,64)/2**len(js[0].li)) for x in r],'labels',len(L)
if __name__=='__main__':
    q={r.n:r for r in facmap.rows()}
    if sys.argv[1]=='check':
        T=table(); l=[int(x) for x in sys.argv[2:]] or [n for n in q if q[n].sets!=[3]]
        for n in l:
            t=time.time(); R=q[n]; js=[run(line(R.kind,R.host,p,nos)) for p,nos in R.lines]; print(n,R.kind,R.host,[p for p,_ in R.lines],*check(R,T,js),'| lanes',[(J.lanes,J.lablanes) for J in js],'records',[J.records for J in js],'start',[(J.start,J.rv) for J in js],'%.1f s'%(time.time()-t),flush=True)
