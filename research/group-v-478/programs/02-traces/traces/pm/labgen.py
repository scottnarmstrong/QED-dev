"""labgen.py REP WORD:g:start:rv OUT [evals] [forge]: the change from the scalar products to the labels as steps with `mon`, from the two end registers
of a run (base/genf.py); the result is compared with the bare list of plans/v/fourloop/traces.  Exact numbers, powers of d-4."""
import sys,struct,random,time,collections,math
sys.dont_write_bytecode=True; PM=((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/traces/pm/'); sys.path.insert(0,PM+'base')
from fractions import Fraction as Fr
from concurrent.futures import ProcessPoolExecutor
import genf
from genf import *
PR61=(1<<61)-1
class LG(genf.G):
    """registers are lists of blocks (head, records); steps with `mon` only; regions by the head under a fixed mask"""
    def __init__(s): super().__init__(); s.regs=[]; s.bd=[]; s.starts=[]
    def give(s,blocks,b,D): s.regs.append(blocks); s.bd.append((b,D)); return len(s.regs)-1
    def mstep(s,terms,mu,zero=False):
        """terms: (integer, mask, val, dn, up, register); mu: the head of the new register"""
        ps=[]; prog=[]; S=s.st; m=0; val={}; where={}
        for c0,mask,vl,dn,up,reg in terms:
            for c,rec in s.regs[reg]:
                if c&mask!=vl: continue
                a=((c-dn)<<EX)+up; m0=m
                for k,x in rec:
                    assert not (k>>EX)&mask
                    k+=a; x=x*c0
                    if k in val: val[k]+=x; where[k].append(m)
                    else: val[k]=x; where[k]=[m]
                    m+=1
                ps.append(m-m0)
            prog.append((max(c0,0),max(-c0,0),('mon',mask,vl,dn,up),reg)); S['blocks']+=len(s.regs[reg])
        val={k:x%MOD for k,x in val.items()}
        OFF=sum(1<<(B_*k+B_-1) for k in range(ND)); hi=0; mx=0
        for x in set(val.values()):
            y=x+OFF
            for k in range(ND):
                d=abs((y>>(B_*k)&((1<<B_)-1))-(1<<(B_-1)))
                if d: hi=max(hi,k); mx=max(mx,d)
        rows=max(map(len,where.values()),default=0); b=mx.bit_length(); left=max((rows+1)*abs(c0)*(1<<s.bd[r][0]) for c0,_,_,_,_,r in terms)
        assert b<=29 and left+(1<<b)<1<<31,(b,rows,left)
        s.bd.append((b,hi)); s.ineq.append((b,hi,rows,(left+(1<<b)).bit_length()))
        reg=collections.defaultdict(list)
        for k,x in val.items(): reg[(1<<40,0) if not x else ((k>>EX)&mu,mu)].append(k)
        perm=[0]*m; o=0; R=[]; bl=[]
        for (c,mu_),ks in sorted(reg.items()):
            ks.sort(key=lambda k:(-len(where[k]),where[k][0])); sizes=[]
            for j in range(len(where[ks[0]])):
                n=0
                for k in ks:
                    if len(where[k])<=j: break
                    perm[where[k][j]]=o+n; n+=1
                o+=n; sizes.append(n)
            R.append((c,mu_,sizes)); S['rows']+=len(sizes)
            if c<1<<40: bl.append((c,[(k-(c<<EX),val[k]) for k in ks])); S['n']+=len(ks)
            else: S['zero']+=len(ks)
        assert not zero or not bl
        if all(perm[i]==i for i in range(m)): sw,ns=[0]*m,0
        else: sw,ns=genf.benes(perm)
        S['regions']+=len(R); S['pieces']+=len(ps); S['m']+=m; S['m*st']+=m*ns; S['stages']+=ns; S['maxm']=max(S['maxm'],m); s.M.append((m,len(ps),len(R),ns))
        s.steps.append((len(s.regs),0,prog,(sw,ns,R))); s.regs.append(bl); return len(s.regs)-1
    def relay(s,reg,mv):
        """a new register with head 0: fields of the full key (mask, shift) move"""
        bl=[]
        for c,rec in s.regs[reg][::-1]:      # the blocks turn round, as in PMLab.lean
            l=[]; bl.append((0,l))
            for k,x in rec:
                k+=c<<EX; n=0
                for m,sh in mv: n+=(k&m)<<sh if sh>=0 else (k&m)>>-sh
                l.append((n,x))
        s.regs.append(bl); s.bd.append(s.bd[reg]); return len(s.regs)-1
def cost(a):
    """records of the elimination in this order (first variable first); f: {(tag, scalar key 4 bits each)}"""
    f,order,L=a; S={k<<56:1+(hash(k)*7919)%PR61 for k in f}; ops=0      # random values: accidental zeros do not count
    for v in order:
        by={}
        for k,x in S.items(): by.setdefault(k>>(56+4*v)&15,{})[k]=x
        M=max(by)
        if not M: continue
        r={}; u=1<<(56+4*v)
        for e in range(M,0,-1):
            st=by.get(e,{}) if e==M else r
            if e<M:
                ops+=len(by.get(e,{}))
                for k,x in by.get(e,{}).items(): st[k]=(st.get(k,0)+x)%PR61
            ops+=len(st)*len(L[v]); r={}
            for m,c in L[v].items():
                d=m-u
                for k,x in st.items(): r[k+d]=(r.get(k+d,0)+x*c)%PR61
        b0=by.get(0,{}); ops+=len(b0)
        for k,x in b0.items(): r[k]=(r.get(k,0)+x)%PR61
        S={k:x for k,x in r.items() if x}
    return ops
def search(f,L,N,ex,rnd):
    base=sorted(range(14),key=lambda v:-len(L[v])); cur=(cost((f,base,L)),base); n=stall=0
    while n<N and stall<8:
        c=[]
        for _ in range(16):
            q=list(cur[1])
            for _ in range(rnd.choice((1,1,2))): i=rnd.randrange(14); x=q.pop(i); q.insert(rnd.randrange(14),x)
            c.append(q)
        r=min(zip(ex.map(cost,[(f,q,L) for q in c]),c)); n+=16
        if r[0]<cur[0]: cur=r; stall=0
        else: stall+=1
    return cur
def labels(J,g,Yb,Xb,bdY,bdX,N,ex):
    A=LG(); VS=sorted((v,ij) for ij,v in VAR.items() if ij[0]<=ij[1]); G=J.G; F=[]; half=[]
    for v,(i,j) in VS:
        q=G[i][j]; h=any(c%2 for z,c in q.items() if z>=0); half.append(h)
        F.append({(1<<(4*z) if z>=0 else 0):(c if h else c//2) if z>=0 else (2*c if h else c) for z,c in q.items() if c})
    unit=lambda m:sum((m>>(4*z)&15)<<(3*z) for z in range(14))
    full=lambda bl:[((c<<EX)+k,x) for c,l in bl for k,x in l]
    ex4=lambda k:sum((k>>(3*v)&7)<<(4*v) for v in range(14))
    KD=11+4*AA; Y=A.give(Yb,*bdY); X=X0=A.give(Xb,*bdX); rnd=random.Random(1); info_={}
    allk=[k for k,_ in full(Yb)+full(Xb)]; D=max(sum(k>>(3*v)&7 for v in range(14) if half[v]) for k in allk)
    def go(reg,tag):
        """tag: the digit of the open index is a passive field"""
        fk=full(A.regs[reg]); mx=[max(k>>(3*v)&7 for k,_ in fk) for v in range(14)]
        c0,order=search([ex4(k)|((k>>(EX+KD)&15)<<56) for k,_ in fk],F,N,ex,rnd); order=[v for v in order if mx[v]]
        degs=sorted({sum(k>>(3*v)&7 for v in range(14) if half[v]) for k,_ in fk}); need=len(degs)>1
        bits=sum(mx[v].bit_length() for v in order)+(3 if tag else 0); info_[reg]=(len(fk),'order search',c0,'bits',bits,'+3',D,'degrees',degs)
        def layout(withdeg):
            pos={}; p=0
            for v in order: pos[v]=p; p+=mx[v].bit_length()
            if tag: pos['k']=p; p+=3
            if withdeg: pos['d']=p; p+=3
            assert p<=35,p; mv=[]
            for v in order:
                w=(1<<mx[v].bit_length())-1; mv.append((w<<(3*v),EX+pos[v]-3*v))
                if withdeg and half[v]: mv.append((w<<(3*v),EX+pos['d']-3*v))
            if tag: mv.append((7<<(EX+KD),pos['k']-KD))
            fm={v:((1<<mx[v].bit_length())-1)<<pos[v] for v in order}
            if tag: fm['k']=7<<pos['k']
            if withdeg: fm['d']=7<<pos['d']
            return pos,fm,mv
        if bits+6<=35 or not need:       # the sum of the largest degrees needs six bits
            pos,fm,mv=layout(need); r=A.relay(reg,mv); v0=order[0]
            S=A.mstep([(1,0,0,0,0,r)],fm[v0]|(fm['d'] if need else 0)); wd=need
        else:
            # the degree alone, the weights, then the layout without the degree
            keep=[(7<<(3*v),0) for v in order]+([(15<<(EX+KD),0)] if tag else [])
            dg=[((7<<(3*v)),EX+20-3*v) for v in order if half[v]]
            r=A.relay(reg,keep+dg); S=A.mstep([(1,0,0,0,0,r)],7<<20); S=A.mstep([(1<<(D-d),7<<20,d<<20,d<<20,0,S) for d in degs],0)
            pos,fm,mv=layout(False); r=A.relay(S,mv); S=A.mstep([(1,0,0,0,0,r)],fm[order[0]]); wd=False
        if not need and D!=degs[0]: scale=1<<(D-degs[0])
        else: scale=1
        for i,v in enumerate(order):
            m=fm[v]; u=1<<pos[v]; nx=fm[order[i+1]] if i+1<len(order) else (fm['k'] if tag else 0)
            sel=[(1<<(D-d),m|fm['d'],d<<pos['d'],d<<pos['d']) for d in degs] if wd else [(scale if i==0 else 1,m,0,0)]
            M=mx[v]; R=None
            present={c&m for c,_ in A.regs[S]}
            for e in range(M,0,-1):
                T=[]
                # e = M: the products directly from S; below: the products of the last register, which holds everything with digit e
                for lm,c in F[v].items():
                    if R is None: T+=[(c*w,mk,vl+e*u,dn+u,unit(lm),S) for w,mk,vl,dn in sel]
                    else: T.append((c,m,e*u,u,unit(lm),R))
                if (e-1)*u in present: T+=[(w,mk,vl+(e-1)*u,dn,0,S) for w,mk,vl,dn in sel]
                T=[t for t in T if any(c&t[1]==t[2] for c,_ in A.regs[t[5]])]
                R=A.mstep(T,(m if e>1 else 0)|(nx if e==1 else 0))
            S=R; wd=False
        return S,(fm['k'],pos['k']) if tag else None
    nm=A.st['m']; S0,_=go(Y,False); a=A.st['m']; SX,(km,kp)=go(X,True) if any(l for _,l in Xb) else (None,(0,0)); b=A.st['m']
    # the part of the momentum transfer is orthogonal to p: checked in the scalar products
    if len(Xb)==1 and Xb[0][1]: X=A.mstep([(1,0,0,0,0,X)],15<<KD); Xb=A.regs[X]
    ks=sorted({c>>KD&15 for c,l in Xb if l}); g3=lambda i,j:1<<(3*VAR[i,j])
    # signs of the lines
    n=len(J.seq); w=[dict() for _ in range(5)]
    for j,z in enumerate(J.seq):
        if z[0]=='p':
            for q,e in J.lv(z[1]): l=J.li[z[1]]; w[q][l]=w[q].get(l,0)+e*J.sgn((j+J.start)%n)
    w=[{l:c for l,c in q.items() if c} for q in w]
    A.zero=None                         # the X part can be zero (D0891)
    if ks: A.zero=A.mstep([(1,15<<KD,k<<KD,k<<KD,g3(0,k-1) if k>1 else 0,X) for k in ks],0,zero=True)
    c0=A.st['m']; W={}
    for q in range(1,5) if ks else ():
        T=[]
        for k in ks:
            i,j=min(q,k-1),max(q,k-1); v=VAR[i,j]
            for lm,c in F[v].items(): T.append((c*(1 if half[v] else 2),km,k<<kp,k<<kp,unit(lm),SX))
        W[q]=A.mstep(T,0)
    d0=A.st['m']
    # end: fields of 5 bits; the exponents of the numerator, the inverse labels from an offset
    pos5=[5*i for i in range(8)]+[43+5*(i-8) for i in range(8,14)]; mv=[(7<<(3*i),pos5[i]-3*i) for i in range(14)]
    R0=A.relay(S0,mv); W5={q:A.relay(W[q],mv) for q in W}; lines={l for q in w for l in q}; off=sum(1<<pos5[l] for l in lines)
    end=A.mstep([(1,0,0,0,off,R0)]+[(2*c,0,0,0,off-(1<<pos5[l]),W5[q]) for q in W for l,c in w[q].items()],0)
    stat={'Y':a-nm,'X':b-a,'W0':c0-b,'W':d0-c0,'end':A.st['m']-d0}
    return A,(Y,X0),end,D,lines,pos5,stat,info_
def compare(rep,J,g,A,end,D,lines,pos5):
    """with the bare list: exponent of the list = base - exponent here"""
    base=list(J.base); base[J.li[g]]+=1; L={}
    for y in open(((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/fourloop/traces/%s.d')%rep):
        y=y.split(); p=[0]*7
        for i in range(int(y[16])): p[int(y[17+3*i])]=int(y[19+3*i])
        L[tuple(map(int,y[2:16]))]=[sum(p[j]*math.comb(j,k)*4**(j-k) for j in range(k,7)) for k in range(7)]
    OFF=sum(1<<(B_*k+B_-1) for k in range(ND)); r=set(); keys=set()
    for c,l in A.regs[end]:
        for k,x in l:
            k+=c<<EX; e=tuple(base[i]-((k>>pos5[i]&31)-(i in lines)) for i in range(14)); y=x+OFF; q=[(y>>(B_*i)&((1<<B_)-1))-(1<<(B_-1)) for i in range(7)]; keys.add(e)
            if e not in L: return 'label not in the list',e
            for a,b in zip(q,L[e]):
                if (a==0)!=(b==0): return 'different',e
                if b: r.add(Fr(a,b))
    return 'ratio',[str(x) for x in r],'labels',len(keys),'of',len(L)
def dump2(A,starts,end,fn,forge=''):
    """starts: registers from the run; then in the order of their numbers relays and steps; end register with its records"""
    o=bytearray(); u32=lambda x:o.extend(struct.pack('<I',x)); u64=lambda x:o.extend(struct.pack('<Q',x))
    def big(x): b=x.to_bytes((x.bit_length()+7)//8,'little'); u32(len(b)); o.extend(b)
    def blk(r):
        bl=A.regs[r]; u32(len(bl))
        for c,l in bl: u64(c); u32(len(l)); big(int.from_bytes(b''.join((x+(k<<V_)).to_bytes(W//8,'little') for k,x in l),'little'))
    def tree(R):
        if len(R)==1:
            c,mu,sz=R[0]
            if c<1<<40: o.append(0); u64(c); u64(mu)
            else: o.append(1)
            u32(len(sz)); [u32(z) for z in sz]; return
        tot=sum(sum(r[2]) for r in R); a=0; i=0
        while i<len(R)-1 and (i==0 or 2*(a+sum(R[i][2]))<=tot): a+=sum(R[i][2]); i+=1
        o.append(2); u32(a); tree(R[:i]); tree(R[i:])
    st={r:(prog,h) for r,_,prog,h in A.steps}; u32(1<<max(1,(A.st['maxm']-1).bit_length())); u32(len(starts)); [(u32(A.bd[r][0]),u32(A.bd[r][1]),blk(r)) for r in starts]
    u32(len(A.regs)-len(starts)); hit=0
    for r in range(len(starts),len(A.regs)):
        if r in A.rel:
            s,mv=A.rel[r]; u32(0); u32(r-1-s); u32(len(mv))
            for m,sh in mv: big(m); u32(1 if sh>=0 else 0); u32(abs(sh))
            continue
        prog,(sw,ns,R)=st[r]; b,Dg=A.bd[r]; u32(1); u32(b); u32(Dg); u32(max(len(z[2]) for z in R)-1 if R else 0); u32(len(prog))
        for p,q,ins,s in prog:
            if forge=='term' and r==end and not hit: p,hit=p+1,1
            big(p); big(q); u32(r-1-s); [u64(z) for z in ins[1:4]]; big(ins[4])
        u32(len(sw)); u32(ns)
        if sw: o.extend(struct.pack('<%dQ'%len(sw),*sw)); tree(R)
    u32(len(A.regs)-1-end); u32(A.bd[end][0]); u32(A.bd[end][1]); blk(end); open(fn,'wb').write(o); return len(o)
_r=LG.relay
def relay(s,reg,mv): r=_r(s,reg,mv); s.__dict__.setdefault('rel',{})[r]=(reg,mv); return r
LG.relay=relay
if __name__=='__main__':
    rep=sys.argv[1]; w,g,s,rv=sys.argv[2].split(':'); g=int(g); t=time.time(); J=job(w,g); keep=genf.benes; genf.benes=lambda p:([0]*len(p),1); B,X,Y,log=build(J,g,int(s),int(rv)); genf.benes=keep
    print(rep,sys.argv[2],'run lanes',B.st['m'],'%.0f s'%(time.time()-t),flush=True)
    if '-n' in sys.argv: genf.benes=lambda p:([0]*len(p),1)
    with ProcessPoolExecutor(4) as ex: A,starts,end,D,lines,pos5,stat,inf=labels(J,g,B.regs[Y],B.regs[X],B.bd[Y],B.bd[X],int(sys.argv[4]) if len(sys.argv)>4 else 160,ex)
    print('lanes',A.st['m'],stat,'steps',len(A.steps),'weight 2^',D,'blocks',A.st['blocks'],'regions',A.st['regions'],'largest step',A.st['maxm'],'most digits/degree/rows/inequality',[max(z) for z in zip(*A.ineq)]); print(inf)
    print('bare list:',compare(rep,J,g,A,end,D,lines,pos5),'%.0f s'%(time.time()-t))
    if '-n' not in sys.argv: print('bytes',dump2(A,starts,end,sys.argv[3],sys.argv[5] if len(sys.argv)>5 else ''))
