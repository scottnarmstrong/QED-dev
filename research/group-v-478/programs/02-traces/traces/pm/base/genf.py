"""gen.py: hints for PM.lean, in exactly the order of its contributions; exact numbers"""
import sys,math,collections,time,struct
from mach import *
W=285; KB=68; L6=6
XB=int(__import__('os').environ.get('XB','4')); DM=(1<<B_)+XB   # powers of d - XB; the dimension in the lanes
CB=11                     # the code in the key: blade 11 bits, digits from bit 11
W=296; GMASK=2047
gradeC=lambda c:bin(c&2047).count('1')
dh=lambda q,t:t<<(11+4*q)
dig=lambda q,c:c>>(11+4*q)&15
def kv(e,m): return dh(m-5,e+1)<<EX if m>=5 else (gv(e,m) if e or m else 0)
def ko(q,m): return (dh(q,m+3)+dh(m-5,8+q))<<EX if m>=5 else dh(q,m+1)<<EX
def rem(q,t): return dh(q,t) if t<=5 else dh(q,t)+dh(t-8,8+q)
def emit(ins,p,q,st,g):
    """for each block its pieces (factor p-q, key, records) in the order of Flat.lean; st: [(head,[(key,value)])]"""
    O=[]
    ls=ins[-1]
    for c,rec in st:
        o=[]; gr=gradeC(c); O.append(o)
        def moves(c,cutk,news,one):
            if gr>g+1: return
            P,Q=p,q
            for m in ls:
                if c>>m&1:
                    for key in cutk(m): o.append((P,Q,((c-(1<<m))<<EX)+key,rec))
                    P,Q=Q,P
                elif m in news and gr+1<=g: o.append((P,Q,(c+(1<<m))<<EX,rec))
            if one and gr<=g: o.append((p,q,c<<EX,rec))
        if ins[0]!='one': assert not (c&2047)&~sum(1<<m for m in ls)
        if ins[0]=='one':
            if gr<=g: o.append((p,q,c<<EX,rec))
        elif ins[0]=='vec': v=ins[1]; moves(c,lambda m:[kv(e,m) for e in v],v,True)
        elif ins[0]=='opn': moves(c,lambda m:[ko(ins[1],m)],[5+ins[1]],False)
        else:
            qq=ins[1]
            if c>>(5+qq)&1:
                if gr<=g+1:
                    D=DM; A,B=p*D+q*(gr-1),q*D+p*(gr-1)
                    if bin((c&2047)>>(6+qq)).count('1')&1: A,B=B,A
                    o.append((A,B,(c-(1<<(5+qq)))<<EX,rec))
            else:
                t=dig(qq,c)
                if t:
                    assert t in ins[2]; c2=c-rem(qq,t)
                    if t<=5: moves(c2,lambda m:[kv(t-1,m)],[t-1],False)
                    else: moves(c2,lambda m:[ko(t-8,m)],[5+t-8],False)
        o.reverse()
    return O
def full(ins,st):
    """the instruction with the letters and digits that can occur"""
    ls={0,1,2,3,4}|{m for c,_ in st for m in range(5,11) if c>>m&1}; sr=lambda l:tuple(sorted(l,reverse=True))
    if ins[0] in ('id','one'): return ('one',())
    if ins[0]=='vec': assert all(e==1 for _,e in ins[1]); return ('vec',tuple(i for i,_ in ins[1]),sr(ls))
    if ins[0]=='opn': return ('opn',ins[1],sr(ls|{5+ins[1]}))
    qq=ins[1]; ts=sorted({dig(qq,c) for c,_ in st if not c>>(5+qq)&1}-{0}); return ('cls',qq,tuple(ts),sr(ls|{t-3 for t in ts if t>=8}))
def benes(perm):
    """perm[i] = place of lane i at the end.  Returns the switch word of each lane and the number of stages; gaps 1,2,..,2^(p-1),..,2,1"""
    m=len(perm); p=max(1,math.ceil(math.log2(m))) if m>1 else 0; ns=max(0,2*p-1); sw=[0]*m
    todo=[(0,0,perm)]      # (depth e, offset c, permutation in the sublattice c + 2^e i)
    while todo:
        e,c,pr=todo.pop(); n=len(pr)
        if n<2: continue
        if n==2:
            if pr[0]==1: sw[c]|=1<<e
            continue
        inv=[0]*n
        for i,d in enumerate(pr): inv[d]=i
        side=[-1]*n       # subnetwork of each input
        def loop(i):      # input i goes through 0
            while i<n and side[i]<0:
                side[i]=0; d=pr[i]^1
                if d>=n: return
                j=inv[d]; side[j]=1; i=j^1
        if n&1: loop(n-1)
        for i in range(0,n,2):
            if side[i]<0: loop(i)
        A=[0]*((n+1)//2); Bq=[0]*(n//2)
        for i in range(n):
            (A if side[i]==0 else Bq)[i>>1]=pr[i]>>1
        g=1<<e
        for i in range(0,n-1,2):
            if side[i]==1: sw[c+i*g]|=1<<e
            if side[inv[i]]==1: sw[c+i*g]|=1<<(ns-1-e)
        todo.append((e+1,c,A)); todo.append((e+1,c+g,Bq))
    return sw,ns
def apply_net(x,sw,ns):
    m=len(x); p=(ns+1)//2; a=list(x)
    for s in range(ns):
        g=1<<min(s,ns-1-s)
        for i in range(m-g):
            if not i&g and sw[i]>>s&1: a[i],a[i+g]=a[i+g],a[i]
    return a
class G:
    def __init__(s): s.steps=[]; s.regs=[]; s.st=collections.Counter(); s.chk=False; s.M=[]; s.bd=[(1,0)]; s.ineq=[]
    def bound(s,terms,ps,val,where,g):
        """largest digit (bits) and degree of the new register; the left side of the inequality of the test"""
        OFF=sum(1<<(B_*k+B_-1) for k in range(ND)); M=(1<<B_)-1; hi=0; mx=0
        for x in set(val.values()):
            y=x+OFF
            for k in range(ND):
                d=abs((y>>(B_*k)&M)-(1<<(B_-1)))
                if d: hi=max(hi,k); mx=max(mx,d)
        rows=max(map(len,where.values())); b=mx.bit_length(); left=0
        for cs,ins,reg,_ in [t for t in terms if t[2] is not None]:
            c=[sum(cs[j]*math.comb(j,k)*XB**(j-k) for j in range(k,len(cs))) for k in range(len(cs))]
            left=max(left,(rows+1)*sum(map(abs,c))*(7 if ins[0]=='cls' else 1)*(1<<s.bd[reg][0]))
        s.bd.append((b,hi)); s.ineq.append((b,hi,rows,(left+(1<<b)).bit_length()))
    def step(s,terms,need,g):
        """terms: (coefficient list in d, ins, register number)"""
        ps=[]; prog=[]; S=s.st
        for cs,ins,reg,_ in [t for t in terms if t[2] is not None]:
            cs=[sum(cs[j]*math.comb(j,k)*XB**(j-k) for j in range(k,len(cs))) for k in range(len(cs))]
            p=sum(max(c,0)<<(B_*k) for k,c in enumerate(cs)); q=sum(max(-c,0)<<(B_*k) for k,c in enumerate(cs))
            ins=full(ins,s.regs[reg])
            for o in emit(ins,p,q,s.regs[reg],g): ps+=o
            prog.append((p,q,ins,reg)); S['blocks']+=len(s.regs[reg])
        nd=sum(dh(q,15) for q in need); val={}; where={}; m=0
        for P,Q,ka,rc in ps:
            C=(P-Q)%MOD
            for k,x in rc:
                k+=ka; x=x*C%MOD
                if k in val: val[k]=(val[k]+x)%MOD; where[k].append(m)
                else: val[k]=x; where[k]=[m]
                m+=1
        s.bound(terms,ps,val,where,g)
        reg=collections.defaultdict(list)
        for k,x in val.items():
            if not x: reg[1<<40,0].append(k); continue
            c=k>>EX; mu=2047|nd
            for q in need:
                t=dig(q,c)
                if t>=8: mu|=dh(t-8,15)
            reg[c&mu,mu].append(k)
        perm=[0]*m; o=0; R=[]; bl=[]
        for (c,mu),ks in sorted(reg.items()):
            ks.sort(key=lambda k:(-len(where[k]),where[k][0])); sizes=[]
            for j in range(len(where[ks[0]])):
                n=0
                for k in ks:
                    if len(where[k])<=j: break
                    perm[where[k][j]]=o+n; n+=1
                o+=n; sizes.append(n)
            R.append((c,mu,sizes)); S['rows']+=len(sizes)
            if c<1<<40: bl.append((c,[(k-(c<<EX),val[k]) for k in ks])); S['n']+=len(ks)
            else: S['zero']+=len(ks)
        if all(perm[i]==i for i in range(m)): sw,ns=[0]*m,0
        else: sw,ns=benes(perm)
        if s.chk and ns: a=apply_net(list(range(m)),sw,ns); assert all(perm[a[i]]==i for i in range(m))
        S['regions']+=len(R); S['pieces']+=len(ps); S['m']+=m; S['m*st']+=m*ns; S['stages']+=ns; S['maxm']=max(S['maxm'],m); s.M.append((m,len(ps),len(R),ns))
        s.steps.append((g,prog,(sw,ns,R))); s.regs.append(bl); return len(s.regs)-1
def build(J,g,start,rv,chk=False):
    it=items(J,g,rv); n=len(it); seq=it[start:]+it[:start]; mup=it.index(('i',MU)); ls=(-1)**(len(J.word)+1-1); er=ls; esg=1 if not rv else -1
    lv=lambda s:tuple((b,e) for b,e in enumerate([1]+[J.act[s]>>z&1 for z in range(4)]) if e); P=((0,1),)
    sgn=lambda pos:-ls*(-1 if ((pos>mup) if not rv else (pos<mup)) else 1)
    A=G(); A.chk=chk; A.cuts=[]; A.regs.append([(0,[(0,1)])]); X=0; Y=None; ox=set(); nE=seq.index(('E',)); op=lambda q,o:('cls' if q in o else 'opn',q)
    def nxt(j,isX):
        if j+1>=len(seq): return (AA,) if isX else ()
        z=seq[j+1]
        if z[0]=='i': return (z[1],) if z[1] in ox else ()
        if z[0]=='E': return tuple(q for q in ((MU,) if isX else (MU,AA)) if q in ox or q==AA)
        return (AA,) if isX and j+1>nE else ()
    log=[]
    for j,z in enumerate(seq):
        r=len(seq)-1-j+(4 if ('E',) in seq[j+1:] else 0)
        if z[0]=='E':
            c0=[-8*er,4*er]; c1=[0,8*er,-4*er]; mu=op(MU,ox); amu=(MU,) if MU in ox else ()
            HX=A.step([([1],('vec',P),X,0)],amu,r+4); b=A.step([([1],mu,HX,0)],(),r+3); U=[(c0,mu,X,0),(c1,('id',),b,0)]
            if Y is not None:
                HY=A.step([([1],('vec',P),Y,0)],(AA,)+amu,r+3); t1=A.step([([1],('cls',AA),HY,0)],amu,r+2); t2=A.step([([1],mu,HY,0)],(AA,),r+2); U+=[([esg],mu,t1,0),([-esg],('cls',AA),t2,0)]
            u=A.step(U,(),r+1); t3=A.step([([1],('opn',AA),HX,0)],amu,r+2); x=A.step([([esg],mu,t3,0),([-esg],('opn',AA),b,0)],(),r+1); ox^={MU}
            Y=A.step([([1],('vec',P),u,0),(c0,('id',),b,0)],nxt(j,0),r); X=A.step([([1],('vec',P),x,0)],nxt(j,1),r)
        elif z[0]=='i':
            o=op(z[1],ox); ox^={z[1]}; Y=A.step([([1],o,Y,0)],nxt(j,0),r) if Y is not None else None; X=A.step([([1],o,X,0)],nxt(j,1),r)
        else:
            pos=(j+start)%n; v=('vec',lv(z[1])); Y=A.step([([1],v,Y,0),([2*sgn(pos)],('cls' if j>nE else 'opn',AA),X,0)],nxt(j,0),r); X=A.step([([1],v,X,0)],nxt(j,1),r)
        log.append((z,A.st['m'])); A.cuts.append((len(A.steps),[r for r in (Y,X) if r is not None]))
    J.seq=seq; J.sgn=sgn; J.lv=lv; J.start=start; return A,X,Y,log
def model2(S,OV=4.5e-6,BY=1.2e-9):
    l=W/8*BY; return (S['m*st']*9+S['m']*60)*l,OV*(S['stages']*9+S['pieces']*7+S['blocks']*50+S['regions']*30+S['rows']*9)
def parts(A,cuts,lim):
    """cuts: [(number of steps, registers that live there)]; parts with at most `lim` lane-stages, if a single stage allows it"""
    o=[]; i=0; live=[0]; cost=lambda a,b:sum(m*(ns+4) for m,_,_,ns in A.M[a:b])
    while i<len(A.steps):
        c=[x for x in cuts if x[0]>i]; best=c[0]
        for x in c:
            if cost(i,x[0])<=lim: best=x
        o.append((i,best[0],live,best[1])); i,live=best
    return o
def dump(A,part,fn):
    o=bytearray(); u32=lambda x:o.extend(struct.pack('<I',x)); u64=lambda x:o.extend(struct.pack('<Q',x)); i0,i1,live,end=part; env=list(live)
    def big(x): b=x.to_bytes((x.bit_length()+7)//8,'little'); u32(len(b)); o.extend(b)
    def blk(r):
        bl=A.regs[r]; u32(len(bl))
        for c,l in bl: u64(c); u32(len(l)); o2=bytearray(); [o2.extend((x+(k<<V_)).to_bytes(W//8,'little')) for k,x in l]; big(int.from_bytes(o2,'little'))
    def tree(R):
        if len(R)==1:
            c,mu,sz=R[0]
            if c<1<<40: o.append(0); u64(c); u64(mu)
            else: o.append(1)
            u32(len(sz)); [u32(z) for z in sz]; return
        tot=sum(sum(r[2]) for r in R); a=0; i=0
        while i<len(R)-1 and (i==0 or 2*(a+sum(R[i][2]))<=tot): a+=sum(R[i][2]); i+=1
        o.append(2); u32(a); tree(R[:i]); tree(R[i:])
    mm=max(m for m,_,_,_ in A.M[i0:i1]); u32(1<<max(1,(mm-1).bit_length())); u32(len(live)); [(u32(A.bd[r][0]),u32(A.bd[r][1]),blk(r)) for r in live]; u32(i1-i0)
    for j in range(i0,i1):
        g,prog,(sw,ns,R)=A.steps[j]; u32(g); u32(A.bd[j+1][0]); u32(A.bd[j+1][1]); u32(max(len(z[2]) for z in R)-1 if R else 0); u32(len(prog)); nl=lambda l:(u32(len(l)),[u32(i) for i in l])
        for p,q,ins,reg in prog:
            big(p); big(q); u32(len(env)-1-env.index(reg)); k=['one','vec','opn','cls','mon'].index(ins[0]); u32(k)
            if k==1: nl(ins[1]); nl(ins[2])
            elif k==4: [u64(z) for z in ins[1:4]]; big(ins[4])
            elif k: u32(ins[1]); [nl(l) for l in ins[2:]]
        env.append(j+1); u32(len(sw)); u32(ns)
        if sw: o.extend(struct.pack('<%dQ'%len(sw),*sw)); tree(R)
    u32(len(end))
    for r in end: u32(len(env)-1-env.index(r)); blk(r)
    open(fn,'wb').write(o); return len(o)
if __name__=='__main__':
    import pickle
    w,g,s,rv=sys.argv[1].split(':'); J=job(w,int(g)); t=time.time(); A,X,Y,log=build(J,int(g),int(s),int(rv),len(sys.argv)>4)
    print(dict(A.st),'model bytes %.1f s, operations %.1f s'%model2(A.st),'generated in %.0f s'%(time.time()-t))
    SH=lambda x:x
    fl=lambda r:{0:[(((k&((1<<EX)-1))+(((k>>EX)+c)>>11<<EX)),x) for c,l in A.regs[r] for k,x in l]}
    assert all(c&2047==0 for r in (X,Y) for c,_ in A.regs[r])
    print('value/target',testval(J,int(g),fl(X),fl(Y)),'steps',len(A.steps))
    print('digit bits, degree, rows, bits of the inequality:',A.ineq); print('largest',[max(z) for z in zip(*A.ineq)])
    P=parts(A,A.cuts,int(float(sys.argv[3])*1e6))
    sr=sum(len(l) for p in P[1:] for r in p[2] for _,l in A.regs[r])
    bits=sum(sum(max(0,m-(m>>1 if 0 else 0))*0 for _ in range(1)) for m,_,_,ns in A.M)
    swb=0
    for m,_,_,ns in A.M:
        for q in range(ns): gp=1<<min(q,ns-1-q); swb+=sum(min(gp,max(0,m-gp-i)) for i in range(0,m,2*gp)) if m<4096 else m//2
    print('switch bits',swb,'per lane %.1f'%(swb/A.st['m']),'records stored at the cuts',sr)
    for i,p in enumerate(P): print('part',i,p,'lanes',sum(m for m,_,_,_ in A.M[p[0]:p[1]]),'lane-stages',sum(m*ns for m,_,_,ns in A.M[p[0]:p[1]]),'bytes',dump(A,p,sys.argv[2]+'.%d.bin'%i),flush=True)
