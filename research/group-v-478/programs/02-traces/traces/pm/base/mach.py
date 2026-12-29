"""mach.py: the proved instructions (LineTrace.exec) on packed records, exact.
Ring: d -> 2^b modulo 2^V, scalar product number i -> T^(8^i).  A record is (value, key), key = exponents (43 bits) + 2^43 (code >> 11).
A register is {head: [(key,value)]}, head = blade (11 bits) + digits of the letters that its users close.
A step: new register = sum of coefficient(d) * instruction(register)."""
import sys,math,collections,time
from wedge import *
XB_=int(__import__('os').environ.get('XB','4')); B_=31; ND=7; V_=B_*ND; MOD=1<<V_; EX=43
def dpoly(cs): return sum(c<<(B_*k) for k,c in enumerate(cs))%MOD
pas=gen4.pas; grade=gen4.grade
def gv(i,j): return 0 if i==j==0 else 1<<(3*VAR[i,j])
# contributions of one instruction on a head: list of (new blade, code to add to the digits (may be negative), key of the exponents, integer coefficient, power list)
def elem(ins,bl,digs,g):
    """bl: blade; digs: {q: digit} known digits. yields (blade', dig change as integer over code>>11, exponent key, coefficient list in d)"""
    o=[]
    def new(i,c,co,dc,ex): 
        if not c>>i&1: o.append((c+(1<<i),dc,ex,co*(-1)**pas(0,c,i)))
    def tag(j,y,c,co,dc,ex):
        if c>>j&1: o.append((c-(1<<j),dc+y,ex,co*(-1)**pas(0,c,j)))
    D=lambda q,t: t<<(4*q)
    def vec(v,c,co,dc):
        for i,e in v: new(i,c,co*e,dc,0)
        for j in range(5):
            if c>>j&1:
                for i,e in v: o.append((c-(1<<j),dc,gv(i,j),co*e*(-1)**pas(0,c,j)))
        for q in range(6):
            if c>>(5+q)&1:
                for i,e in v: tag(5+q,D(q,i+1),c,co*e,dc,0)
    def opn(q,c,co,dc):
        new(5+q,c,co,dc,0)
        for i in range(5): tag(i,D(q,i+1),c,co,dc,0)
        for r in range(6): tag(5+r,D(q,8+r)+D(r,8+q),c,co,dc,0)
    k=ins[0]
    if k=='id': o.append((bl,0,0,1))
    elif k=='vec': o.append((bl,0,0,1)); vec(ins[1],bl,1,0)
    elif k=='opn': opn(ins[1],bl,1,0)
    elif k=='cls':
        q=ins[1]
        if bl>>(5+q)&1: s=(-1)**pas(0,bl,5+q); o.append((bl-(1<<(5+q)),0,0,(-s*(grade(bl)-1),s)))
        else:
            t=digs[q]; assert t
            if t<=5: vec([(t-1,1)],bl,1,-D(q,t))
            else: opn(t-8,bl,1,-D(q,t)-D(t-8,8+q))
    return [x for x in o if grade(x[0])<=g]
class M:
    def __init__(s): s.st=collections.Counter(); s.steps=[]; s.hist=collections.Counter()
    def step(s,terms,need,g):
        """terms: (coefficient list, ins, register, need of that register)"""
        T=collections.defaultdict(list)       # target blade -> contributions
        for cs,ins,reg,nd in terms:
            if reg is None: continue
            for hd,rec in reg.items():
                bl=hd&2047; digs={q:hd>>(11+4*q)&15 for q in nd}
                for b2,dc,ex,co in elem(ins,bl,digs,g):
                    if isinstance(co,int): co=(co,)
                    pc=[0]*(len(cs)+len(co)-1)
                    for i,x in enumerate(cs):
                        for j,y in enumerate(co): pc[i+j]+=x*y
                    T[b2].append((hd,rec,(dc<<EX)+ex,tuple(pc)))
        out={}; S=s.st
        # split by the digits that the users need
        mask=sum(15<<(4*q) for q in need)<<EX; blocks=collections.defaultdict(list)
        for b2,L in T.items():
            for n,(hd,rec,kc,pc) in enumerate(L):
                c=dpoly(pc); sub=collections.defaultdict(list)
                for (k,x) in rec:
                    k2=k+kc; assert k2>=0; sub[k2&mask].append((k2,x*c%MOD))
                for dg,l in sub.items(): blocks[b2+((dg>>EX)<<11)].append((l,pc,len(l)==len(rec)))
        for hd,L in blocks.items():
            mult=collections.Counter(); val={}
            for l,pc,_ in L:
                for k,x in l: mult[k]+=1; val[k]=(val.get(k,0)+x)%MOD
            m=sum(mult.values()); n=len(mult); p=math.ceil(math.log2(m)) if m>1 else 0; R=max(mult.values())
            if n==m: st=0 if len(L)==1 else 0       # nothing to add: any order
            else: st=2*p-1
            S['blocks']+=1; S['contrib']+=len(L); S['m']+=m; S['n']+=n; S['rows']+=R; S['stages']+=st; S['m*st']+=m*st; S['split']+=sum(not z for _,_,z in L)
            S['neg']+=sum(len(l) for l,pc,_ in L if len(pc)==1 and pc[0]<0); S['sc']+=sum(len(l) for l,pc,_ in L if len(pc)>1 or abs(pc[0])>1); S['maxm']=max(S['maxm'],m); S['maxR']=max(S['maxR'],R)
            S['nosort']+=m if n==m else 0
            r=[(k,x) for k,x in val.items() if x]
            S['zero']+=n-len(r)
            if r: out[hd]=r
        return out
def run(J,g,start,rv):
    m=1; it=items(J,g,rv); n=len(it); seq=it[start:]+it[:start]; mup=it.index(('i',MU)); ls=(-1)**(len(J.word)+1-1); er=ls*m; esg=1 if not rv else -1
    lv=lambda s:tuple((b,e) for b,e in enumerate([1]+[J.act[s]>>z&1 for z in range(4)]) if e); P=((0,1),)
    sgn=lambda pos:-ls*m*(-1 if ((pos>mup) if not rv else (pos<mup)) else 1)
    A=M(); X={0:[(0,1)]}; Y=None; ox=set(); nE=seq.index(('E',))
    op=lambda q,o:('cls' if q in o else 'opn',q)
    def nxt(j,isX):
        """letters that the users of the register after stage j close"""
        if j+1>=len(seq): return (AA,) if isX else ()
        z=seq[j+1]; o=set(ox); 
        if z[0]=='i': return (z[1],) if z[1] in o else ()
        if z[0]=='E': return tuple(q for q in ((MU,) if isX else (MU,AA)) if q in o or q==AA)
        return (AA,) if isX and j+1>nE else ()
    ndX=ndY=(); log=[]
    for j,z in enumerate(seq):
        rest=seq[j+1:]; r=len(rest)+(4 if ('E',) in rest else 0)
        if z[0]=='E':
            c0=[-8*er,4*er]; c1=[0,8*er,-4*er]; mu=op(MU,ox); amu=(MU,) if MU in ox else ()
            HX=A.step([([1],('vec',P),X,ndX)],amu,r+4); b=A.step([([1],mu,HX,amu)],(),r+3)
            U=[(c0,mu,X,ndX),(c1,('id',),b,())]
            if Y is not None:
                HY=A.step([([1],('vec',P),Y,ndY)],(AA,)+amu,r+3); t1=A.step([([1],('cls',AA),HY,(AA,)+amu)],amu,r+2); t2=A.step([([1],mu,HY,(AA,)+amu)],(AA,),r+2)
                U+=[([esg],mu,t1,amu),([-esg],('cls',AA),t2,(AA,))]
            u=A.step(U,(),r+1); t3=A.step([([1],('opn',AA),HX,amu)],amu,r+2); x=A.step([([esg],mu,t3,amu),([-esg],('opn',AA),b,())],(),r+1); ox^={MU}
            nX,nY=nxt(j,1),nxt(j,0)
            Y=A.step([([1],('vec',P),u,()),(c0,('id',),b,())],nY,r); X=A.step([([1],('vec',P),x,())],nX,r)
        elif z[0]=='i':
            o=op(z[1],ox); ox^={z[1]}; nX,nY=nxt(j,1),nxt(j,0)
            X=A.step([([1],o,X,ndX)],nX,r); Y=A.step([([1],o,Y,ndY)],nY,r) if Y is not None else None
        else:
            pos=(j+start)%n; v=('vec',lv(z[1])); nX,nY=nxt(j,1),nxt(j,0)
            Y2=A.step([([1],v,Y,ndY),([2*sgn(pos)],('cls' if j>nE else 'opn',AA),X,ndX)],nY,r); X=A.step([([1],v,X,ndX)],nX,r); Y=Y2
        ndX,ndY=nX,nY; log.append((z,sum(map(len,X.values())),sum(map(len,Y.values())) if Y else 0,A.st['m']))
    J.seq=seq; J.sgn=sgn; J.lv=lv; J.start=start
    return A,X,Y,log
def model(S,w=300,OV=4.5e-6,BY=1.2e-9,ops=9):
    lane=w/8*BY; return S['m*st']*ops*lane+(S['m']*25)*lane+OV*(S['stages']*ops+S['contrib']*8+S['blocks']*20+S['rows']*8)
def testval(J,g,X,Y):
    r=GRing(); f=lambda x: sum((((x+(sum(1<<(B_*k+B_-1) for k in range(ND))))>>(B_*k)&((1<<B_)-1))-(1<<(B_-1)))*pow(r.d-XB_,k,PR) for k in range(ND))%PR
    conv=lambda l: {sum((k>>(3*i)&7)<<(4*i) for i in range(14)):f(x) for k,x in l}
    X2={}
    for hd,l in X.items():
        for k,x in l: X2.setdefault((hd&2047)+((k>>EX)<<11),[]).append((k&((1<<EX)-1),x))
    return value(J,g,{c:conv(l) for c,l in X2.items()},{0:conv(Y[0])},r)
if __name__=='__main__':
    for a in sys.argv[1:]:
        w,g,s0,rv0=a.split(':'); g=int(g); best=[]
        for rv in ((0,1) if rv0=='*' else [int(rv0)]):
            for s in (range(19) if s0=='*' else [int(s0)]):
                J=job(w,g); t=time.time(); A,X,Y,log=run(J,g,s,rv); best.append((model(A.st),s,rv,A,X,Y,log,J))
        best.sort(key=lambda x:x[0])
        for q in best[:3]: print(a,'start',q[1],'rv',q[2],'model %.1f s'%q[0],dict(q[3].st),flush=True)
        q=best[0]; print('   value/target',testval(q[7],g,q[4],q[5]),'end',len(q[4]),set(q[5]),'terms',sum(map(len,q[4].values())),len(q[5][0]))
        if len(best)==1: print(*q[6],sep='\n')
