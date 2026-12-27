"""Lean files for QED.Algebra.CompactCert from the output of cert.py.

usage: python emit.py IN.wire OPERATORS OUTDIR MODULE NAMESPACE [TITLE] [packed|explicit|exists]
OPERATORS is the file NAME.in. Here cut.py and group.py import this file as a module. Writes OUTDIR/Data.lean (data and kernel checks)
and OUTDIR/Reduction.lean (the theorem). The last argument is the form of the coefficients of the
masters: packed in numbers, written out, or only their existence.
"""
import json,sys
sys.set_int_max_str_digits(0)
BIAS=6
def polyd(a):
    w,i,j,k=[a>>(8*l)&255 for l in range(4)];a>>=32;d={}
    for z in range(k):
        for y in range(j):
            for x in range(i):
                c=(a&((1<<w)-1))-(1<<(w-1));a>>=w
                if c:d[x,y,z]=c
    return d
def dense(d):
    n=[max(m[l] for m in d)+1 for l in range(3)]
    w=2
    while not all(-(1<<(w-1))<=c<(1<<(w-1)) for c in d.values()):w+=1
    assert max(n)<=128 and w<256
    u=sum(1<<(w-1+w*l) for l in range(n[0]*n[1]*n[2]))
    for (x,y,z),v in d.items():u+=v<<(w*(x+n[0]*(y+n[1]*z)))
    return w|n[0]<<8|n[1]<<16|n[2]<<24|u<<32
unzig=lambda n:n//2 if n%2==0 else -(n//2)-1
def templates(path,N,two):
    f=open(path);nx=lambda:[int(x) for x in next(f).split()]
    ops=[[nx() for _ in range(nx()[0])] for _ in range(nx()[0])]
    if two:zeros=[int(sum([bool(j&5),bool(j&10),bool(j&16)])<2) for j in range(32)]
    else:zeros=nx()
    T=[]
    for o,ls in enumerate(ops):
        by={}
        for l in ls:
            sh=tuple(l[:N]);j,c,k=l[N:N+3]
            # variables of a form: 0 constant, 1 first (d or h), 2 second (T), 3 third (U)
            i=1 if j==-1 else (0 if k==0 else k+1)
            assert not(j==-1 and k)
            by.setdefault(sh,{})
            key=(i,N if j==-1 else j);by[sh][key]=by[sh].get(key,0)+c
        for sh,l in by.items():T.append((o,list(sh),[(i,j,c) for (i,j),c in l.items() if c]))
    zs=[s for s in range(1<<N) if zeros[s]]
    zset=set(zs)
    for s in zs:
        for i in range(N):assert s&~(1<<i) in zset
    mx=[s for s in zs if all(s>>i&1 or (s|1<<i) not in zset for i in range(N))]
    masks=[sum(8<<(4*i) for i in range(N) if not s>>i&1) for s in mx]
    return T,masks,len(ops)
def lab(n):return sum((x+BIAS)<<(4*i) for i,x in enumerate(n))
def unlab(l,N):return [(l>>(4*i)&15)-BIAS for i in range(N)]
class Cert:
    def __init__(s,wire,tpath,two=False,W=64,H=48):
        info=json.load(open(wire));s.N=N=5 if two else 9;H=max(H,info.get('hbits',79)+1);W=max(W,H+16);s.W,s.H=W,H;s.box=info['box']
        s.T,s.zs,nop=templates(tpath,N,two)
        up,um=0,1;s.T=[(o+2,sh,l) for o,sh,l in s.T];s.nop=nop
        lim=1<<(4*N);fix=lambda l:l&(lim-1)
        s.rows=[];syms={}
        for r in info['rows']:
            k=fix(r[1])
            if r[0]=='T':o=um
            elif r[0]=='M':o=up
            elif r[0]=='I':o=r[2]+2
            else:
                d=tuple(b-a for a,b in zip(unlab(k,N),unlab(fix(r[2]),N)))
                if d not in syms:
                    syms[d]=nop+2+len(syms);s.T+=[(syms[d],[0]*N,[(0,N,1)]),(syms[d],list(d),[(0,N,-1)])]
                o=syms[d]
            s.rows.append(k+o*lim)
        s.m=max(max(map(abs,sh)) for o,sh,l in s.T)
        for r in s.rows:assert all(s.m<=(r>>(4*i)&15)<=14-s.m for i in range(N)),(s.m,unlab(r&(lim-1),N))
        s.nT=sum(r[0]=='T' for r in info['rows']);s.nM=sum(r[0]=='M' for r in info['rows'])
        D,E,F=s.box;st=W*(D+1);su=st*(E+1);s.st,s.su=st,su
        ev=lambda d:sum(c<<(W*x+st*y+su*z) for (x,y,z),c in d.items())
        pr=[polyd(p) for p in info['primes']];sg=[1 if ev(p)>0 else -1 for p in pr]
        s.primes=[dense({m:c*t for m,c in p.items()}) for p,t in zip(pr,sg)]
        fid={};fs=[]
        for f in info['factors']:
            sc=unzig(f&((1<<64)-1));e=f>>64
            for i,t in enumerate(sg):
                if t<0 and (e>>(4*i))&1:sc=-sc
            fs.append((sc,fid.setdefault(e,len(fid))))
        s.factors=list(fid)
        s.base=[]
        for b in info['base']:
            sc,f=fs[b&65535];sc*=unzig(b>>16&((1<<96)-1));p=polyd(b>>112)
            if sc<0:sc=-sc;p={m:-c for m,c in p.items()}
            assert sc<1<<96
            s.base.append(f|sc<<16|dense(p)<<112)
        from flint import fmpz_mpoly_ctx
        R=fmpz_mpoly_ctx.get(('x','y','z'));pf=[R.from_dict(polyd(p)) for p in info['primes']]
        def full(f):
            r=R.constant(unzig(f&((1<<64)-1)));e=f>>64
            for i,p in enumerate(pf):r*=p**(e>>(4*i)&15)
            return r
        mono=lambda p:[tuple(map(int,k))+(int(c),) for k,c in p.terms()]
        s.q=mono(full(info['factors'][0]));s.tg=[];s.ms=[]
        for i,(r,b) in enumerate(zip(info['rows'],info['base'][:s.nT+s.nM])):
            p=R.from_dict(polyd(b>>112))*unzig(b>>16&((1<<96)-1));n=unlab(fix(r[1]),N)
            if i<s.nT:assert b&65535==0;s.tg.append((n,mono(p)))
            else:s.ms.append((n,mono(p*full(info['factors'][b&65535]))))
        s.codes=[sum(((c>>(6*i)&63)-32+32768)<<(16*i) for i in range(4)) for c in info['codes']]
        def col(a):
            n=a>>36&255
            es=sorted(((a>>(44+24*i))&0xffffff for i in range(n)),key=lambda e:-(e&65535))
            return n|sum(e<<(24*i) for i,e in enumerate(es))<<8|fix(a&((1<<36)-1))<<(8+24*n)
        s.layers=[[col(a) for a in l] for l in info['layers']];s.rest=[col(a) for a in info['rest']]
chunks=lambda xs,n:[xs[i:i+n] for i in range(0,len(xs),n)]
def tree(ws):
    if len(ws)==1:return '(leaf %d)'%ws[0]
    if len(ws)==8:return '(t8 '+' '.join(map(str,ws))+')'
    m=1<<(len(ws)-1).bit_length()-1
    return '(node %d %s %s)'%(m,tree(ws[:m]),tree(ws[m:]))
def jt(xs,f='node'):
    if len(xs)==1:return xs[0][1]
    m=len(xs)//2
    return f'({f} {sum(a for a,_ in xs[:m])} {jt(xs[:m],f)} {jt(xs[m:],f)})'
HEAD="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
"""
def short(pre,items,width=98,sep=', '):
    if 'Poly3' in pre:width=2000
    """a bracketed list with lines of at most `width` characters"""
    L=[pre+'['];
    for i,t in enumerate(items):
        u=t+(',' if i<len(items)-1 else ']')
        if len(L[-1])+len(u)+1>width:L.append('  '+u)
        else:L[-1]+=(' ' if L[-1][-1]==',' else '')+u
    if not items:L[-1]+=']'
    return '\n'.join(L)
def poly(p):return ['(%d, %d, %d, %d)'%t for t in p]
def lists(L,name,l,doc,explicit=True):
    """the sides; long polynomials and long lists are cut, since a long list is slow to elaborate"""
    if not explicit:
        L.append(f'/-- {doc} -/\n'+short(f'def {name} : List (List Int) := ',['['+', '.join(map(str,n))+']' for n,_ in l]));return
    it=[];k=0
    for n,p in l:
        if len(p)>40:
            ps=[]
            for c in chunks(p,40):
                L.append(short(f'def {name}P{k} : Poly3 := ',poly(c)));ps.append(f'{name}P{k}');k+=1
            t=' ++ ('.join(ps)+')'*(len(ps)-1)
        else:t='['+', '.join(poly(p))+']'
        it.append((f'([{", ".join(map(str,n))}], {t})',len(p)))
    gs=[[]];cnt=0
    for t,j in it:
        if cnt+j+3>60 and gs[-1]:gs.append([]);cnt=0
        gs[-1].append(t);cnt+=j+3
    ty='List (List Int × Poly3)'
    if len(gs)==1:L.append(f'/-- {doc} -/\n'+short(f'def {name} : {ty} := ',gs[0]))
    else:
        for j,g in enumerate(gs):L.append(short(f'def {name}{j} : {ty} := ',g))
        L.append(f'/-- {doc} -/\ndef {name} : {ty} := '+' ++ ('.join(f'{name}{j}' for j in range(len(gs)))+')'*(len(gs)-1))
def pack(C,p):
    D,E,F=C.box;d={t[:3]:t[3] for t in p};b=1<<(C.H-1);g=0
    for t,c in d.items():assert -b<=c<b and t[0]<D and t[1]<E and t[2]<F
    for k in range(F):
        for j in range(E):
            for i in range(D):g+=(d.get((i,j,k),0)+b)<<(C.W*i+C.st*j+C.su*k)
    return g
def emit(C,mode='packed',chunk=64):
    """the data and the theorems checked by the kernel; the arguments of Checks"""
    L=[];N=C.N
    def defs(name,ws,size=chunk):
        r=[]
        for j,x in enumerate(chunks(ws,size)):
            L.append(f'def {name}_{j} : Tree := {tree(x)}');r.append((len(x),f'{name}_{j}'))
        return r
    D,E,F=C.box;doc=lambda t:L.append(f'/-- {t} -/')
    doc('The dimensions of the encoding.');L.append(f'def box : Box := ⟨{C.W}, {C.H}, {D}, {E}, {F}⟩')
    doc('The templates of the relations.')
    L.append(short('def rels : List Term := ',['⟨%d, [%s], [%s]⟩'%(o,', '.join(map(str,sh)),', '.join('(%d, %d, %d)'%t for t in l)) for o,sh,l in C.T]))
    doc('The sectors which vanish, by the bits 3 of the digits of the components which are not positive.')
    L.append(short('def zeros : List Nat := ',list(map(str,C.zs))))
    qs=chunks(C.q,40)
    for j,c in enumerate(qs):
        if len(qs)>1:L.append(short(f'def q{j} : Poly3 := ',poly(c)))
    if len(qs)==1:L.append('/-- The common denominator. -/\n'+short('def q : Poly3 := ',poly(C.q)))
    else:L.append('/-- The common denominator. -/\ndef q : Poly3 := '+' ++ ('.join(f'q{j}' for j in range(len(qs)))+')'*(len(qs)-1))
    lists(L,'target',C.tg,'The target: index vectors and coefficients.')
    if mode=='packed':
        for j,(n,p) in enumerate(C.ms):
            g=pack(C,p);w=C.W*C.box[0];ds=[]
            while g:ds.append(g&((1<<w)-1));g>>=w
            L.append(f'def mc{j} : Nat := glue {w} ['+', '.join(map(str,ds))+']')
        doc('The masters, and their coefficients packed in numbers.')
        L.append(short('def masters : List (List Int × Nat) := ',[f"([{', '.join(map(str,n))}], mc{j})" for j,(n,p) in enumerate(C.ms)]))
    else:lists(L,'masters',C.ms,'The masters'+(' and their coefficients.' if mode=='explicit' else '.'),mode=='explicit')
    x=defs('cd',C.codes);doc('The affine forms.');L.append(f'def codes : Tree := {jt(x)}')
    L.append('def primes : List Nat := ['+', '.join(map(str,C.primes))+']')
    x=defs('fa',C.factors);L.append(f'def facs : Tree := {jt(x)}')
    x=defs('an',C.base);doc('The stored multipliers.');L.append(f'def anch : Tree := {jt(x)}')
    doc('The number packed in the word of a stored multiplier.')
    L.append(f'def first : Nat → Nat :=\n  stored {C.W} {C.st} {C.su} box.cfg.bias\n    (facs.get (powers (unpack {C.W} {C.st} {C.su} 0 1) primes))')
    x=defs('k',C.rows,256);doc('The rows.');L.append(f'def rows : Tree := {jt(x)}')
    stack=[0];lv=[]
    for j,l in enumerate(C.layers):
        x=defs(f'r{j}',l);k=0;level=0
        while stack and stack[-1]==level:stack.pop();level+=1;k+=1
        stack.append(level);lv.append(f'({k}, {len(l)}, {jt(x)})')
    doc('The columns with a new multiplier.');L.append(short('def layers : Layers := ',lv))
    x=defs('t',C.rest);doc('The other columns.');L.append(f'def rest : Tree := {jt(x)}')
    R=len(C.rows);n=sum(a&255 for l in C.layers+[C.rest] for a in l)
    da,db,dc=[max(u[i] for u in C.q) for i in range(3)]
    pt='box.W (str1 box.W box.D) (str2 box.W box.D box.E)';sc='[(0, 0, 0, 1)]'
    ms=(f'sideOk box {N} 0 (rows.get fun k => k) v\n      (Poly3.at2 {pt} {sc}) (Poly3.norm {sc})\n      0 0 0 masters target.length'
        if mode=='explicit' else f'packOk {N} 0 (rows.get fun k => k) v masters target.length' if mode=='packed' else f'unitOk {N} 0 (rows.get fun k => k) masters target.length')
    L.append(f'theorem small : smallOk box {C.m} {N} rels codes rows q {da} {db} {dc} target.length masters.length {R} = true := by\n  decide +kernel')
    L.append(f'theorem arith : arithOk box codes first anch layers rest {R} (fun v =>\n    sideOk box {N} 1 (rows.get fun k => k) v (q.at2 {pt})\n      q.norm {da} {db} {dc} target 0 &&\n    {ms}) = true := by\n  decide +kernel')
    L.append(f'theorem link : (colsOf layers rest).all (linkCol {N} (units {N} ++ rels) zeros (rows.get fun k => k)\n    (codes.get fun a => a) {R}) = true := by\n  decide +kernel')
    L.append(f'theorem count_cols : (colsOf layers rest).sum cLen = {n} := by\n  decide +kernel')
    L.append(f'theorem count_rows : rows.sum (kept {N} (units {N} ++ rels) zeros) = {n} := by\n  decide +kernel')
    L.append(f'theorem labels_ok : sortedL (labels (colsOf layers rest)) 0 = true := by\n  decide +kernel')
    return L,f'box {C.m} {N} rels zeros codes rows first anch layers rest q {da} {db} {dc}\n    target masters.length {R} {n} fun {"_" if mode=="exists" else "v"} =>\n      {ms}',R
def write(C,path,mod,ns,title,extra='',mode='packed'):
    """path/Data.lean and path/Reduction.lean, modules mod.Data and mod.Reduction, namespace ns"""
    import os
    L,args,R=emit(C,mode);N=C.N
    d=HEAD+f"""module

public import QED.Algebra.CompactCert.Core

/-!
# {title}: data and kernel checks

Generated file. The data are read by the functions of `QED.Algebra.CompactCert.Core`; the theorems
are proved by evaluation in the kernel.
-/

@[expose] public section

namespace {ns}

noncomputable section

open QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree

"""+'\n\n'.join(('\n'.join(L)).split('\n/-- ')).replace('\n\n','\n\n/-- ')+f"""

end

end {ns}
"""
    ev={'packed':'box.val u.2','explicit':'u.2.eval'}.get(mode);lem={'packed':'reduction_packed','explicit':'reduction'}.get(mode)
    if ev:st=f"""/-- **The reduction.** For every function `I` on index vectors, with values in a commutative ring,
which satisfies the relations at the rows of the certificate and vanishes at the zeros. -/
theorem reduction {{K : Type*}} [CommRing K] (I : (Fin {N} → ℤ) → K) (x y z : K)
    (hI : Solves rels zeros rows (target.length + masters.length) {R} I x y z) :
    q.eval x y z * (target.map fun u => u.2.eval x y z * I (vec {N} u.1)).sum =
      (masters.map fun u => {ev} x y z * I (vec {N} u.1)).sum :=
  checks.{lem} I x y z hI"""
    else:st=f"""/-- **The reduction.** There are integer polynomials in the box, read off from numbers `v i`, such
that this identity holds for every function `I` on index vectors, with values in a commutative ring,
which satisfies the relations at the rows of the certificate and vanishes at the zeros. -/
theorem reduction : ∃ v : ℕ → ℕ, ∀ {{K : Type*}} [CommRing K] (I : (Fin {N} → ℤ) → K) (x y z : K),
    Solves rels zeros rows (target.length + masters.length) {R} I x y z →
    q.eval x y z * (target.map fun u => u.2.eval x y z * I (vec {N} u.1)).sum =
      ((List.range masters.length).map fun j => box.val (v (target.length + j)) x y z *
        I (vec {N} (masters.getD j []))).sum :=
  checks.reduction_exists"""
    r=HEAD+f"""module

public import {mod}.Data
public import QED.Algebra.CompactCert.Reduction

/-!
# {title}
{extra}-/

@[expose] public section

namespace {ns}

open QED.Algebra.CompactCert

/-- The checks of the certificate. -/
theorem checks : Checks {args} :=
  ⟨small, arith, link, count_cols, count_rows, labels_ok⟩

{st}

end {ns}
"""
    os.makedirs(path,exist_ok=True);open(path+'/Data.lean','w').write(d);open(path+'/Reduction.lean','w').write(r)
    print('box',C.W,C.H,C.box,'rows',len(C.rows),'cols',len(C.rest)+sum(map(len,C.layers)),'layers',len(C.layers),'anchors',len(C.base),'terms',len(C.T),'zeros',len(C.zs),'bytes',len(d),'lines',d.count('\n'),flush=True)
if __name__=='__main__':
    a=sys.argv
    C=Cert(a[1],a[2],two='ops.txt' in a[2])
    write(C,a[3],a[4],a[5],a[6] if len(a)>6 else 'Certificate',mode=a[7] if len(a)>7 else 'packed')
