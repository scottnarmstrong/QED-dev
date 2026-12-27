"""Certificates modulo (d-4)^E for families with one mass parameter T: Lean files for
QED.Algebra.CompactCert.CutChecks. The variables are x = T, y = d - 4.

usage: python cut.py IN.sol OPERATORS E OUTDIR MODULE NAMESPACE [TITLE] [packed|exists] [split] [decimal]
IN.sol is the output of low.py, which holds the solution modulo a power of d-4 which is at least E,
and OPERATORS is the file NAME.in. Writes OUTDIR/Data.lean and OUTDIR/Reduction.lean. With split the
checks are written to OUTDIR/Arith1.lean, Arith2.lean and Link.lean, so that each needs less memory.
Long numbers are written in hexadecimal, and the coefficients of the masters are computed from their
stored form. With decimal the output is as before: decimal numbers, coefficients written out.
"""
import math,os,pickle,random,re,sys
from collections import Counter,defaultdict
import cert
from emit import HEAD,templates,lab,unlab,chunks,tree,jt,short,poly,BIAS
sys.set_int_max_str_digits(0);RNG=random.Random(1);SALT=os.environ.get('SALT','1')=='1'
def salt(a):
    """The kernel caches expressions by a hash value, which for a number depends only on its lowest
    64 bits. So 64 random bits are put below the number; the definitions remove them again."""
    return a<<64|RNG.getrandbits(64) if SALT else a
SH='(Nat.shiftRight %s 64)' if SALT else '%s'
def low(p,E):return {m:c for m,c in p.items() if m[1]<E}
def mul(p,q,E=10**9):
    r={}
    for (i,j),c in p.items():
        for (k,l),e in q.items():
            if j+l<E:m=(i+k,j+l);r[m]=r.get(m,0)+c*e
    return {m:c for m,c in r.items() if c}
def size(p):
    w=1+max(abs(c).bit_length() for c in p.values())
    return 80+w*(max(m[0] for m in p)+1)*(max(m[1] for m in p)+1)
def dense(p):
    """the input of unpack"""
    n=[max(m[l] for m in p)+1 for l in (0,1)];w=1+max(abs(c).bit_length() for c in p.values())
    assert max(n)<=128 and w<256
    u=sum(1<<(w-1+w*l) for l in range(n[0]*n[1]))+sum(c<<(w*(i+n[0]*j)) for (i,j),c in p.items())
    return w|n[0]<<8|n[1]<<16|1<<24|u<<32
# With PAY bits in the environment more multipliers are stored: each one which needs at most this
# number of bits for each entry of its column after the ninth (measured: a stored multiplier takes
# the kernel as much memory as nine entries). Every part of the arithmetic check
# computes the multipliers which are not stored, so this lowers its time and memory.
PAY=int(os.environ.get('PAY','0'));FREE=9
# With THREE=1 the arithmetic check has three parts: the target, and twice one half of the other
# columns. The stored multipliers are then unpacked by QED.Algebra.CompactCert.Unpack.
THREE=os.environ.get('THREE')=='1'
def shorten(rows,jobs,cost,ok):
    """for the order given by jobs: the shortest column for each multiplier, and which ones to store"""
    by=defaultdict(list);last=defaultdict(list);dep={};new=[]
    for i,r in enumerate(rows):
        for a in r:by[a].append(i)
    pos={i:n for n,(i,k) in enumerate(jobs)}
    for k,v in by.items():last[max(v,key=pos.get)].append(k)
    for i,k in jobs:
        if k is not None:
            deep=lambda a:1+max([dep[j] for j in by[a] if j!=i],default=0)
            k=min((a for a in last[i] if ok(i,a)),key=lambda a:(len(by[a]),deep(a)))
            if (len(by[k])-FREE)*PAY>=cost[i]:k=None
        dep[i]=0 if k is None else deep(k)
        new.append((i,k))
    new.sort(key=lambda t:dep[t[0]])
    print('entries of the columns with a new multiplier',sum(len(by[k]) for i,k in new if k is not None),'before',sum(len(by[k]) for i,k in jobs if k is not None),flush=True)
    return new,dep
class CutCert:
    """the certificate modulo y^E"""
    def __init__(s,path,ops,E):
        D=pickle.load(open(path,'rb'));assert E<=D['N'];s.name=D['name'];s.N=N=9;s.E=E
        nT,nM=D['nT'],D['nM'];s.nT,s.nM=nT,nM;R0=nT+nM
        s.q=low(D['q'],E);s.r=min(m[1] for m in s.q)
        s.tg=[];s.ms=[]
        meta=D['meta'];key=lambda l:tuple((l>>(4*i)&15)-BIAS for i in range(N))
        Y=[low(y,E) if y is not None else mul(s.q,t,E) for y,t in zip(D['Y'],D['tg']+[None]*len(D['Y']))]
        s.tg=[(key(r[1]),D['tg'][i]) for i,r in enumerate(meta[:nT])]
        s.ms=[(key(r[1]),Y[nT+i]) for i,r in enumerate(meta[nT:R0])]
        # storage of a multiplier: a product of the prime factors of q, an integer, and a rest
        names=D['names'];e4=names.index('d - 4');pr=D['primes'];F=D['F']
        # the width of a slot and the number of slots of a row, as below: `unpack` spreads n blocks of w bits
        # by halving, with masks which must stay inside of a row of the first variable; `unpackY`
        # spreads a single row each time and does not need this
        s.D=1+max(max(m[0] for y in Y for m in y),max(m[0] for m in s.q)+max(m[0] for _,t in s.tg for m in t))
        s.H=max(max(abs(c).bit_length() for y in Y for c in y.values())+1,48)
        s.W=max(s.H+15,(4*sum(map(abs,s.q.values()))*max(sum(map(abs,t.values())) for _,t in s.tg)).bit_length())
        def fits(p):
            n=max(m[0] for m in p)+1;w=1+max(abs(c).bit_length() for c in p.values())
            return w<=s.W and THREE or w<=s.W and all((n-1)//(2*h)*2*h*s.W+h*w<=s.W*(s.D+1) for h in (1<<k for k in range(7)) if h<n)
        store=[];FAR=10**7
        for i,y in enumerate(Y):
            if i<nT:store.append(None);continue
            if not y:store.append((0,None,1,{(0,0):0}));continue
            e,c,a=F[i];a=low(a,E-e[e4]);A=(size(a),tuple(e),c,a)
            g=math.gcd(*y.values());i0=min(m[0] for m in y);j0=min(m[1] for m in y)
            i0=min(i0,15);b={(m[0]-i0,m[1]-j0):v//g for m,v in y.items()}
            B=(size(b),tuple(i0 if n=='T' else j0 if n=='d - 4' else 0 for n in names),g,b)
            A,B=[(t[0]+(0 if fits(t[3]) else FAR),)+t[1:] for t in (A,B)]     # not stored, if it can be avoided
            store.append(min(A,B,key=lambda t:t[0]))
            if i<R0:assert store[-1][0]<FAR,'a master cannot be unpacked'
        # order of the rows: only pivots without y
        rs=D['rows'][R0:]
        jobs,dep=cert.order(rs,[t[0]+80 for t in store[R0:]],1,ok=lambda i,k:rs[i][k][1]==0)
        if PAY:jobs,dep=shorten(rs,jobs,[t[0]+80 for t in store[R0:]],lambda i,k:rs[i][k][1]==0)
        idx={};layers=defaultdict(list);kept=[]
        for i,k in jobs:
            if k is None:idx[i]=R0+len(kept);kept.append(i)
            else:layers[dep[i]].append((i,k))
        far=[i for i,t in enumerate(store[R0:]) if t is not None and t[0]>=FAR]
        print('multipliers which cannot be unpacked',len(far),'of them stored',sum(i in idx for i in far))
        assert not any(i in idx for i in far)
        for l in sorted(layers):
            for i,k in layers[l]:idx[i]=R0+len(idx)
        s.kept=len(kept);inv=sorted(idx,key=idx.get)
        # rows and templates
        s.T,s.zs,nop=templates(ops,N,False);T=[]
        for o,sh,l in s.T:
            d={}
            for i,j,c in l:
                # variables of a form: 0 constant, 1 T, 2 y;  d = y + 4
                for a,b in (((2,c),(0,4*c)) if i==1 else ((1,c),) if i==2 else ((0,c),)):d[a,j]=d.get((a,j),0)+b
                assert i<3
            T.append((o+2,sh,[(i,j,c) for (i,j),c in sorted(d.items()) if c]))
        s.T=T;s.rows=[];syms={};lim=1<<(4*N)
        for r in meta[:R0]+[meta[R0+i] for i in inv]:
            if r[0] in 'TM':o=1 if r[0]=='T' else 0
            elif r[0]=='I':o=r[2]+2
            else:
                d=tuple(b-a for a,b in zip(key(r[1]),key(r[2])))
                if d not in syms:
                    syms[d]=nop+2+len(syms);s.T+=[(syms[d],[0]*N,[(0,N,1)]),(syms[d],list(d),[(0,N,-1)])]
                o=syms[d]
            s.rows.append((r[1]&(lim-1))+o*lim)
        s.m=max(max(map(abs,sh)) for o,sh,l in s.T)
        for r in s.rows:assert all(s.m<=(r>>(4*i)&15)<=14-s.m for i in range(N)),s.m
        # columns
        def word(c):
            c0,cd,ct=c;v=(c0+4*cd,ct,cd,0);assert max(map(abs,v))<=32 and sum(map(abs,v))<=128
            return sum((a+32768)<<(16*i) for i,a in enumerate(v))
        cols=defaultdict(list)
        for i,r in enumerate(D['rows']):
            for k,c in r.items():cols[k].append((i if i<R0 else idx[i-R0],word(c)))
        cc=Counter(c for v in cols.values() for _,c in v);s.codes=[c for c,_ in cc.most_common()]
        assert len(s.codes)<=256;ids={c:i for i,c in enumerate(s.codes)}
        def enc(k):
            v=sorted(cols.pop(k),reverse=True);assert len(v)<256
            return len(v)|sum((i|ids[c]<<16)<<(24*j) for j,(i,c) in enumerate(v))<<8|lab(k)<<(8+24*len(v))
        s.layers=[[enc(k) for i,k in layers[l]] for l in sorted(layers)]
        s.rest=[enc(k) for k in sorted(cols)]
        s.n=sum(a&255 for l in s.layers+[s.rest] for a in l)
        # the box
        s.hb=max(abs(c).bit_length() for y in Y for c in y.values())
        s.da=max(m[0] for m in s.q)
        s.D=1+max(max(m[0] for y in Y for m in y),s.da+max(m[0] for _,t in s.tg for m in t))
        nq=sum(map(abs,s.q.values()));nt=max(sum(map(abs,t.values())) for _,t in s.tg)
        s.H=max(s.hb+1,48);s.W=max(s.H+15,(4*nq*nt).bit_length())
        s.st=s.W*(s.D+1);s.su=s.st*(E+1)
        # primes with a positive value at the large point; q is the first one
        ev=lambda p:sum(c<<(s.W*i+s.st*j) for (i,j),c in p.items())
        ps=[s.q]+pr;sg=[1 if ev(p)>0 else -1 for p in ps]
        s.primes=[dense({m:c*t for m,c in p.items()}) for p,t in zip(ps,sg)]
        fid={0:0};s.base=[]
        for i in list(range(R0))+[R0+j for j in kept]:
            if i<nT:e,c,a=(1,)+(0,)*len(pr),1,s.tg[i][1]
            else:
                _,e,c,a=store[i];e=(0,)+(tuple(e) if e else (0,)*len(pr))
            for l,t in zip(e,sg):
                assert l<16
                if t<0 and l&1:c=-c
            if c<0:c=-c;a={m:-v for m,v in a.items()}
            assert c<1<<96
            f=fid.setdefault(sum(l<<(4*j) for j,l in enumerate(e)),len(fid));assert f<65536
            s.base.append(f|c<<16|dense(a)<<112)
        s.factors=list(fid)
        print(s.name,'E',E,'order of q',s.r,'box',(s.W,s.H,s.D,E),'bits',s.hb,'rows',len(s.rows),'entries',s.n,'targets',nT,'masters',nM,
              'stored',s.kept,'layers',len(s.layers),'factors',len(s.factors),'bytes of a value',s.st*E//8,'entries x value GB',s.n*s.st*E/8e9,flush=True)
        print('MB binary: stored',sum(b.bit_length() for b in s.base)/8e6,'columns',sum(a.bit_length() for l in s.layers+[s.rest] for a in l)/8e6,'rows',sum(r.bit_length() for r in s.rows)/8e6,'masters',s.nM*s.st*E/8e6)
def pack(C,p):
    b=1<<(C.H-1);assert all(-b<=c<b for c in p.values())
    return sum((p.get((i,j),0)+b)<<(C.W*i+C.st*j) for j in range(C.E) for i in range(C.D))
def sideword(C,n,p):
    """the input of sideOf"""
    w=len(p);assert w<256
    for l,((i,j),c) in enumerate(sorted(p.items())):
        assert i<256 and j<256 and abs(c)<1<<31;w|=(i|j<<8|(c+(1<<31))<<16)<<(8+48*l)
    return lab(n)|w<<(4*C.N)
def hexa(s):
    """long numbers in hexadecimal, where this is shorter"""
    return re.sub(r'(?<![\w.])\d{12,}',lambda m:min(m[0],hex(int(m[0])),key=len),s)
def emit(C,mode,chunk=64,plain=False):
    """definitions, theorems about the arithmetic, theorems about the link, arguments of CutChecks"""
    L=[];N,E=C.N,C.E
    def defs(name,ws,size=chunk):
        r=[]
        for j,x in enumerate(chunks(list(ws),size)):L.append(f'def {name}_{j} : Tree := {tree(x)}');r.append((len(x),f'{name}_{j}'))
        return r
    doc=lambda t:L.append(f'/-- {t} -/')
    doc('The dimensions of the encoding.');L.append(f'def box : Box := ⟨{C.W}, {C.H}, {C.D}, {E}, 1⟩')
    doc('The templates of the relations.')
    L.append(short('def rels : List Term := ',['⟨%d, [%s], [%s]⟩'%(o,', '.join(map(str,sh)),', '.join('(%d, %d, %d)'%t for t in l)) for o,sh,l in C.T]))
    doc('The sectors which vanish, by the bits 3 of the digits of the components which are not positive.')
    L.append(short('def zeros : List Nat := ',list(map(str,C.zs))))
    qs=chunks([(i,j,0,c) for (i,j),c in sorted(C.q.items())],40)
    for j,c in enumerate(qs):L.append(short(f'def q{j} : Poly3 := ',poly(c)))
    doc('The common denominator, without the powers of `y` which are dropped.')
    L.append('def q : Poly3 := '+' ++ ('.join(f'q{j}' for j in range(len(qs)))+')'*(len(qs)-1))
    ts=chunks([sideword(C,n,p) for n,p in C.tg],64)
    for j,t in enumerate(ts):L.append(f'def tw{j} : List Nat := ['+', '.join(map(str,t))+']')
    doc('The target: index vectors and coefficients, in the format of `sideOf`.')
    L.append(f'def target : List (List Int × Poly3) :=\n  sideOf {N} (List.flatten ['+', '.join(f'tw{j}' for j in range(len(ts)))+'])')
    masters=short('def masters : List (List Int × Nat) := ',[f"([{', '.join(map(str,n))}], mc{j})" for j,(n,p) in enumerate(C.ms)])
    if mode=='packed' and plain:
        for j,(n,p) in enumerate(C.ms):
            g=pack(C,p);w=C.W*C.D;ds=[]
            while g:ds.append(g&((1<<w)-1));g>>=w
            L.append(f'def mc{j} : Nat := glue {w} ['+', '.join(map(str,ds))+']')
        doc('The masters, and their coefficients packed in numbers.')
        L.append(masters)
    elif mode!='packed':
        doc('The masters.');L.append(short('def masters : List (List Int) := ',['['+', '.join(map(str,n))+']' for n,_ in C.ms]))
    x=defs('cd',C.codes);doc('The affine forms.');L.append(f'def codes : Tree := {jt(x)}')
    L.append('def primes : List Nat := ['+', '.join(map(str,C.primes))+']')
    x=defs('fa',map(salt,C.factors));L.append(f'def facs : Tree := {jt(x)}')
    x=defs('an',map(salt,C.base));doc('The stored multipliers.');L.append(f'def anch : Tree := {jt(x)}')
    doc('The number packed in the word of a stored multiplier, up to a multiple of the modulus.')
    if THREE:
        L.append(f'def first : Nat → Nat := fun w =>\n  storedY {C.W} {C.st} (Nat.add box.cfg.bias (Nat.shiftLeft (nat_lit 1) {2*C.st*E}))\n'
          f'    (facs.get fun e => powersY box.cut.M (unpackY {C.W} {C.st} 0 1) primes {SH%"e"}) {SH%"w"}')
    else:
        L.append(f'def first : Nat → Nat := fun w =>\n  stored {C.W} {C.st} {C.su} (Nat.add box.cfg.bias (Nat.shiftLeft (nat_lit 1) {2*C.st*E}))\n'
          f'    (facs.get fun e => Nat.mod (powers (unpack {C.W} {C.st} {C.su} 0 1) primes {SH%"e"}) box.cut.M) {SH%"w"}')
    if mode=='packed' and not plain:
        doc('The coefficient of a master, from the word of its multiplier.')
        L.append('def master (w : Nat) : Nat := Nat.land box.cfg.mask (first w)')
        L+=[f'def mc{j} : Nat := master {salt(C.base[C.nT+j])}' for j in range(C.nM)]
        doc('The masters, and their coefficients packed in numbers.');L.append(masters)
    x=defs('k',C.rows,256);doc('The rows.');L.append(f'def rows : Tree := {jt(x)}')
    stack=[0];lv=[]
    for j,l in enumerate(C.layers):
        x=defs(f'r{j}',l);k=0;level=0
        while stack and stack[-1]==level:stack.pop();level+=1;k+=1
        stack.append(level);lv.append(f'({k}, {len(l)}, {jt(x)})')
    doc('The columns with a new multiplier.');L.append(short('def layers : Layers := ',lv))
    x=defs('t',C.rest)
    if THREE:
        h=1+(len(x)-1)//2;y=[x[:1],x[1:h],x[h:]];z=[sum(a for a,_ in t) for t in y];doc('The other columns, in three parts.')
        L+=[f'def rest{c} : Tree := {jt(t)}' for c,t in zip('₁₂₃',y)]+[f'def rest : Tree := node {z[0]} rest₁ (node {z[1]} rest₂ rest₃)']
    else:
        h=len(x)//2 if plain else max(1,len(x)//8);doc('The other columns, in two '+('halves.' if plain else 'parts.'))
        L+=[f'def rest₁ : Tree := {jt(x[:h])}',f'def rest₂ : Tree := {jt(x[h:])}',f'def rest : Tree := node {sum(a for a,_ in x[:h])} rest₁ rest₂']
    R=len(C.rows);pt='box.W (str1 box.W box.D) (str2 box.W box.D box.E)'
    ms=f'packOk {N} 0 (rows.get fun k => k) v masters target.length' if mode=='packed' else f'unitOk {N} 0 (rows.get fun k => k) masters target.length'
    A=[f'theorem small : smallCut box {C.m} {N} rels codes rows q {C.da} target.length masters.length {R} = true := by\n  decide +kernel',
       f'theorem arith₁ : arithOkC box.cut codes first anch layers rest₁ {R} (fun v =>\n    sideCut box {N} 1 (rows.get fun k => k) v (q.at2 {pt})\n      q.norm {C.da} target 0) = true := by\n  decide +kernel',
       f'theorem arith₂ : arithOkC box.cut codes first anch layers rest₂ {R} (fun {"_" if mode=="exists" else "v"} =>\n    {ms}) = true := by\n  decide +kernel']
    if THREE:
        A[2]=A[2].replace('arith₂','arith₃').replace('rest₂','rest₃')
        A.insert(2,f'theorem arith₂ : arithOkC box.cut codes first anch layers rest₂ {R} (fun _ => true) = true := by\n  decide +kernel')
    B=[f'theorem link : (colsOf layers rest).all (linkCol {N} (units {N} ++ rels) zeros (rows.get fun k => k)\n    (codes.get fun a => a) {R}) = true := by\n  decide +kernel',
       f'theorem count_cols : (colsOf layers rest).sum cLen = {C.n} := by\n  decide +kernel',
       f'theorem count_rows : rows.sum (kept {N} (units {N} ++ rels) zeros) = {C.n} := by\n  decide +kernel',
       'theorem labels_ok : sortedL (labels (colsOf layers rest)) 0 = true := by\n  decide +kernel']
    if not plain:L=[l if l.startswith('def k_') else hexa(l) for l in L]    # the rows are read by other scripts
    return L,A,B,f'box {C.m} {N} rels zeros codes rows first anch layers rest q {C.da}\n    target masters.length {R} {C.n} fun {"_" if mode=="exists" else "v"} =>\n      {ms}',R
def write(C,path,mod,ns,title,mode='packed',split=False,plain=False):
    """the files Data.lean, Arith1.lean, Arith2.lean and Link.lean (if split), and Reduction.lean"""
    assert not THREE,'the files with three parts are written by another script'
    L,A,B,args,R=emit(C,mode,plain=plain);N=C.N;os.makedirs(path,exist_ok=True)
    def data(name,imp,what,body):
        t=HEAD+f"""module

public import {imp}

/-!
# {title}: {what}

Generated file. The data are read by the functions of `QED.Algebra.CompactCert.Core`; the theorems
are proved by evaluation in the kernel.
-/

@[expose] public section

namespace {ns}

noncomputable section

open QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree

"""+'\n\n'.join(('\n'.join(body)).split('\n/-- ')).replace('\n\n','\n\n/-- ')+f'\n\nend\n\nend {ns}\n'
        open(f'{path}/{name}.lean','w').write(t);print(name,'bytes',len(t.encode()),'lines',t.count('\n'))
    if not split:data('Data','QED.Algebra.CompactCert.Core','data and kernel checks',L+A+B)
    else:
        # files of at most 1.4 MB; a docstring stays with its definition
        gs=[[]];n=0
        for t in L:
            if n+len(t)>1.4e6 and not (gs[-1] and gs[-1][-1].startswith('/--')):gs.append([]);n=0
            gs[-1].append(t);n+=len(t.encode())+1
        for k,g in enumerate(gs):
            last=k==len(gs)-1
            data('Data' if last else f'Data{k+1}',f'{mod}.Data{k}' if k else 'QED.Algebra.CompactCert.Core','data' if len(gs)==1 else f'data, part {k+1}',g)
    if split:
        data('Arith1',mod+'.Data','kernel check of the arithmetic, first '+('half' if plain else 'part'),A[1:2])
        data('Arith2',mod+'.Data','kernel check of the arithmetic, second '+('half' if plain else 'part'),A[2:])
        data('Link',mod+'.Data','kernel checks of the matrix',A[:1]+B)
    ev,lhs=('box.val u.2 x y z','packed') if mode=='packed' else ('','exists')
    rhs=('(masters.map fun u => box.val u.2 x y z * I (vec %d u.1)).sum'%N if mode=='packed' else
      f'((List.range masters.length).map fun j =>\n        box.val (v (target.length + j)) x y z * I (vec {N} (masters.getD j []))).sum')
    r=HEAD+f"""module

{chr(10).join(f'public import {mod}.{x}' for x in ('Arith1','Arith2','Link')) if split else f'public import {mod}.Data'}
public import QED.Algebra.CompactCert.Cut

/-!
# {title}

Generated file. The variables are `x = T` and `y = d - 4`.
-/

@[expose] public section

namespace {ns}

open QED.Algebra.CompactCert

/-- The checks of the certificate. -/
theorem checks : CutChecks {args} :=
  ⟨small, arithOkC_join arith₁ arith₂, link, count_cols, count_rows, labels_ok⟩

/-- **The reduction modulo `y^{C.E}`.** There are numbers `v` such that this identity holds for every
function `I` on index vectors, with values in a commutative ring, which satisfies the relations at
the rows of the certificate and vanishes at the zeros. The remainder `cutRem` is a combination of
integrals with polynomial coefficients. -/
theorem reduction : ∃ v : ℕ → ℕ, ∀ {{K : Type*}} [CommRing K] (I : (Fin {N} → ℤ) → K) (x y z : K),
    Solves rels zeros rows (target.length + masters.length) {R} I x y z →
    q.eval x y z * (target.map fun u => u.2.eval x y z * I (vec {N} u.1)).sum -
      {rhs} =
        y ^ {C.E} * cutRem box {N} codes (colsOf layers rest).toList q target v I x y z :=
  checks.reduction_{lhs}

end {ns}
"""
    open(path+'/Reduction.lean','w').write(r)
if __name__=='__main__':
    a=sys.argv;C=CutCert(a[1],a[2],int(a[3]))
    write(C,a[4],a[5],a[6],a[7] if len(a)>7 else 'Certificate',mode='exists' if 'exists' in a[8:] else 'packed',split='split' in a[8:],plain='decimal' in a[8:])
