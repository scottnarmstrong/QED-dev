"""One matrix and several targets: Lean files for reductions of single labels of one sector.

Every target has its own common denominator, box and multipliers; the relations, the columns and the
order of the pivots are common.  Reads the files of reduce_labels.py.
"""
import math,os,pickle,random,sys
from collections import Counter,defaultdict
import cert,cut
from cut import low,size,dense,salt,sideword,hexa,SH
from emit import templates,lab,chunks,tree,jt,short,poly
FAR=10**7
# PAY bits in the environment: more multipliers are stored, each one which needs at most this number of bits
# for each entry of its column after the ninth. THREE=1: the arithmetic check has up to three parts, the stored
# multipliers are unpacked by QED.Algebra.CompactCert.Unpack, and the pole check uses QED.DimReg.GaussCert.CutPoleMask.
PAY=int(os.environ.get('PAY','0'));FREE=9;THREE=os.environ.get('THREE')=='1'
def shorten(rows,jobs,cost,ok,nT):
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
            if (len(by[k])-FREE)*PAY*nT>=cost[i]:k=None
        dep[i]=0 if k is None else deep(k)
        new.append((i,k))
    new.sort(key=lambda t:dep[t[0]])
    print('entries of the columns with a new multiplier',sum(len(by[k]) for i,k in new if k is not None),'before',sum(len(by[k]) for i,k in jobs if k is not None),flush=True)
    return new,dep
class Group:
    def __init__(s,sols,ops,Es,PAY=None):
        """sols: solutions of multi.py; Es: powers of d-4"""
        s.D=sols;s.N=N=9;s.Es=Es;s.nT=nT=len(sols)
        s.labels=[d['label'] for d in sols]
        s.M=sorted({m for d in sols for m in d['M']},key=cert.key);s.nM=nM=len(s.M);R0=nT+nM
        rel={}
        for d in sols:rel.update(d['rel'])
        keys=sorted(rel,key=lambda k:(k[0],str(k[1])));rs=[rel[k] for k in keys]
        # storage of a multiplier: a product of prime factors, an integer and a rest
        st=[]
        for d,E in zip(sols,Es):
            assert E<=d['N'];names=d['names'];e4=names.index('d - 4');g=[]
            q=low(d['q'],E);ys=[low(v[0],E) for v in list(d['M'].values())+list(d['Y'].values())]+[q]
            D=1+max(max((m[0] for m in y),default=0) for y in ys);HB=max(max(abs(c).bit_length() for y in ys for c in y.values())+1,48)
            W=max(HB+15,(4*sum(map(abs,q.values()))).bit_length())
            # `unpack` spreads n blocks of w bits by halving, with masks which must stay inside of a row
            def fits(p):
                n=max(m[0] for m in p)+1;w=1+max(abs(c).bit_length() for c in p.values())
                return w<=W and THREE or w<=W and all((n-1)//(2*h)*2*h*W+h*w<=W*(D+1) for h in (1<<k for k in range(7)) if h<n)
            def one(v):
                if v is None:return (0,None,1,{(0,0):0},{})
                y,(e,c,a)=v;y=low(y,E)
                if not y:return (0,None,1,{(0,0):0},{})
                a=low(a,E-e[e4]);A=(size(a),tuple(e),c,a,y)
                h=math.gcd(*y.values());i0=min(min(m[0] for m in y),15);j0=min(m[1] for m in y)
                if 'T' not in names:i0=0
                b={(m[0]-i0,m[1]-j0):v//h for m,v in y.items()}
                B=(size(b),tuple(i0 if n=='T' else j0 if n=='d - 4' else 0 for n in names),h,b,y)
                return min(((t[0]+(0 if fits(t[3]) else FAR),)+t[1:] for t in (A,B)),key=lambda t:t[0])
            st.append([one(d['M'].get(m)) for m in s.M]+[one(d['Y'].get(k)) for k in keys])
        s.st0=st
        cost=[sum(t[nM+i][0]+(80 if t[nM+i][0] else 24) for t in st) for i in range(len(keys))]
        jobs,dep=cert.order(rs,cost,1,ok=lambda i,k:rs[i][k][1]==0)
        if PAY:jobs,dep=shorten(rs,jobs,cost,lambda i,k:rs[i][k][1]==0,nT)
        idx={};layers=defaultdict(list);kept=[]
        for i,k in jobs:
            if k is None:idx[i]=R0+len(kept);kept.append(i)
            else:layers[dep[i]].append((i,k))
        for l in sorted(layers):
            for i,k in layers[l]:idx[i]=R0+len(idx)
        assert all(st[j][nM+i][0]<FAR for i in kept for j in range(nT)) and all(t[i][0]<FAR for t in st for i in range(nM)),'cannot be unpacked'
        s.kept=kept;inv=sorted(idx,key=idx.get)
        s.T,s.zs,nop=templates(ops,N,False);T=[]
        for o,sh,l in s.T:
            d={}
            for i,j,c in l:
                for a,b in (((2,c),(0,4*c)) if i==1 else ((1,c),) if i==2 else ((0,c),)):d[a,j]=d.get((a,j),0)+b
                assert i<3
            T.append((o+2,sh,[(i,j,c) for (i,j),c in sorted(d.items()) if c]))
        s.T=T;s.rows=[];syms={};lim=1<<(4*N)
        def row(n,o):s.rows.append(lab(n)+o*lim)
        for n in s.labels:row(n,1)
        for n in s.M:row(n,0)
        for i in inv:
            n,o=keys[i]
            if type(o)!=tuple:row(n,o+2);continue
            d=tuple(b-a for a,b in zip(n,o))
            if d not in syms:
                syms[d]=nop+2+len(syms);s.T+=[(syms[d],[0]*N,[(0,N,1)]),(syms[d],list(d),[(0,N,-1)])]
            row(n,syms[d])
        # templates without a row are left out
        used={r//lim for r in s.rows};s.T=[t for t in s.T if t[0] in used]
        s.m=max(max(map(abs,sh)) for o,sh,l in s.T)
        for r in s.rows:assert all(s.m<=(r>>(4*i)&15)<=14-s.m for i in range(N)),s.m
        def word(c):
            c0,cd,ct=c;v=(c0+4*cd,ct,cd,0);assert max(map(abs,v))<=32 and sum(map(abs,v))<=128
            return sum((a+32768)<<(16*i) for i,a in enumerate(v))
        cols=defaultdict(list)
        for i,n in enumerate(s.labels):cols[n].append((i,word((-1,0,0))))
        for i,n in enumerate(s.M):cols[n].append((nT+i,word((1,0,0))))
        for i,r in enumerate(rs):
            for k,c in r.items():cols[k].append((idx[i],word(c)))
        cc=Counter(c for v in cols.values() for _,c in v);s.codes=[c for c,_ in cc.most_common()]
        assert len(s.codes)<=256;ids={c:i for i,c in enumerate(s.codes)}
        def enc(k):
            v=sorted(cols.pop(k),reverse=True);assert len(v)<256
            return len(v)|sum((i|ids[c]<<16)<<(24*j) for j,(i,c) in enumerate(v))<<8|lab(k)<<(8+24*len(v))
        s.layers=[[enc(k) for i,k in layers[l]] for l in sorted(layers)]
        s.rest=[enc(k) for k in sorted(cols)];s.R=len(s.rows)
        s.n=sum(a&255 for l in s.layers+[s.rest] for a in l)
        s.t=[Target(s,j) for j in range(nT)]
        print('targets',nT,'masters',nM,'rows',s.R,'entries',s.n,'stored',len(kept),'layers',len(s.layers),flush=True)
    def matrix(s):
        """the definitions of the matrix"""
        L=[];doc=lambda t:L.append(f'/-- {t} -/')
        def defs(name,ws,size=64):
            r=[]
            for j,x in enumerate(chunks(list(ws),size)):L.append(f'def {name}_{j} : Tree := {tree(x)}');r.append((len(x),f'{name}_{j}'))
            return r
        doc('The templates of the relations.')
        L.append(short('def rels : List Term := ',['⟨%d, [%s], [%s]⟩'%(o,', '.join(map(str,sh)),', '.join('(%d, %d, %d)'%t for t in l)) for o,sh,l in s.T]))
        doc('The sectors which vanish, by the bits 3 of the digits of the components which are not\npositive.')
        L.append(short('def zeros : List Nat := ',list(map(str,s.zs))))
        x=defs('cd',s.codes);doc('The affine forms.');L.append(f'def codes : Tree := {jt(x)}')
        x=defs('k',s.rows,256);doc('The rows.');L.append(f'def rows : Tree := {jt(x)}')
        stack=[0];lv=[]
        for j,l in enumerate(s.layers):
            x=defs(f'r{j}',l);k=0;level=0
            while stack and stack[-1]==level:stack.pop();level+=1;k+=1
            stack.append(level);lv.append(f'({k}, {len(l)}, {jt(x)})')
        doc('The columns with a new multiplier.');L.append(short('def layers : Layers := ',lv))
        x=defs('t',s.rest);doc('The other columns.');h=max(1,len(x)//8)
        s.halves=min(len(x),3 if THREE else 2);sm=lambda t:sum(a for a,_ in t)
        if s.halves==3:
            h=1+(len(x)-1)//2;y=[x[:1],x[1:h],x[h:]];s.mid=sm(y[1])
            L.extend([f'def rest{c} : Tree := {jt(t)}' for c,t in zip('₁₂₃',y)]+[f'def rest : Tree := node {sm(y[0])} rest₁ (node {s.mid} rest₂ rest₃)'])
        elif len(x)>1:L.extend([f'def rest₁ : Tree := {jt(x[:h])}',f'def rest₂ : Tree := {jt(x[h:])}',f'def rest : Tree := node {sum(a for a,_ in x[:h])} rest₁ rest₂'])
        else:L.append(f'def rest : Tree := {jt(x)}')
        return L
class Target:
    def __init__(t,s,j):
        d=s.D[j];t.j=j;t.E=E=s.Es[j];t.name=''.join(str(x) if x>=0 else f'm{-x}' for x in d['label']);t.label=d['label']
        t.q=low(d['q'],E);t.r=min(m[1] for m in t.q);assert t.r==d['r'];st=s.st0[j]
        pr=d['primes']
        t.hb=max(abs(c).bit_length() for y in [t.q]+[x[4] for x in st] for c in y.values())
        t.da=max(m[0] for m in t.q);t.D=1+max(t.da,max((m[0] for x in st for m in x[4]),default=0))
        nq=sum(map(abs,t.q.values()));t.H=max(t.hb+1,48);t.W=max(t.H+15,(4*nq).bit_length())
        # q and its prime factors are read by `unpack`, too: D grows until all of them fit
        def fits(p):
            n=max(m[0] for m in p)+1;w=1+max(abs(c).bit_length() for c in p.values())
            return w<=t.W and all((n-1)//(2*h)*2*h*t.W+h*w<=t.W*(t.D+1) for h in (1<<k for k in range(7)) if h<n)
        D0=t.D
        while not THREE and not all(map(fits,[t.q]+pr)):t.D+=1;assert t.D<D0+40
        if t.D>D0:print(t.name,'D',D0,'->',t.D)
        t.st=t.W*(t.D+1);t.su=t.st*(E+1)
        ev=lambda p:sum(c<<(t.W*i+t.st*j) for (i,j),c in p.items())
        ps=[t.q]+pr;sg=[1 if ev(p)>0 else -1 for p in ps]
        # only the factors which occur
        base=[]
        for i in range(s.nT):base.append(((1,)+(0,)*len(pr),1,{(0,0):1}) if i==j else ((0,)*(len(pr)+1),1,{(0,0):0}))
        for i in list(range(s.nM))+[s.nM+k for k in s.kept]:
            _,e,c,a,_=st[i];base.append(((0,)+(tuple(e) if e else (0,)*len(pr)),c,a))
        use=[0]+[l for l in range(1,len(ps)) if any(e[l] for e,_,_ in base)]
        t.primes=[dense({m:c*sg[l] for m,c in ps[l].items()}) for l in use]
        fid={0:0};t.base=[]
        for e,c,a in base:
            for l,g in zip(e,sg):
                assert l<16
                if g<0 and l&1:c=-c
            if c<0:c=-c;a={m:-v for m,v in a.items()}
            assert c<1<<96
            f=fid.setdefault(sum(e[l]<<(4*j) for j,l in enumerate(use)),len(fid));assert f<65536
            t.base.append(f|c<<16|dense(a)<<112)
        t.factors=list(fid);t.gb=s.n*t.st*E/8e9;t.nT,t.nM=s.nT,s.nM
        x=lambda v:sum(b.bit_length() for b in v)/8e6
        print(t.name,'E',E,'order of q',t.r,'box',(t.W,t.H,t.D,E),'bits',t.hb,'own rows',len(d['Y']),'factors',len(t.factors),'entries x value GB %.3f'%t.gb,'MB binary %.3f'%x(t.base),flush=True)
    def data(t,s):
        L=[];doc=lambda x:L.append(f'/-- {x} -/')
        def defs(name,ws,size=64):
            r=[]
            for j,x in enumerate(chunks(list(ws),size)):L.append(f'def {name}_{j} : Tree := {tree(x)}');r.append((len(x),f'{name}_{j}'))
            return r
        doc('The dimensions of the encoding.');L.append(f'def box : Box := ⟨{t.W}, {t.H}, {t.D}, {t.E}, 1⟩')
        qs=chunks([(i,j,0,c) for (i,j),c in sorted(t.q.items())],40)
        if len(qs)>1:
            for j,c in enumerate(qs):L.append(short(f'def q{j} : Poly3 := ',poly(c)))
        doc('The common denominator, without the powers of `y` which are dropped.')
        L.append(short('def q : Poly3 := ',poly(qs[0])) if len(qs)==1 else 'def q : Poly3 := '+' ++ ('.join(f'q{j}' for j in range(len(qs)))+')'*(len(qs)-1))
        doc('The target is one label; the others of the matrix have the coefficient zero.')
        L.append('def target : List (List Int × Poly3) := one labels %d'%t.j)
        L.append('def primes : List Nat := ['+', '.join(map(str,t.primes))+']')
        x=defs('fa',map(salt,t.factors));L.append(f'def facs : Tree := {jt(x)}')
        x=defs('an',map(salt,t.base));doc('The stored multipliers.');L.append(f'def anch : Tree := {jt(x)}')
        doc('The number packed in the word of a stored multiplier, up to a multiple of the modulus.')
        if THREE:L.append(f'def first : Nat → Nat := fun w =>\n  storedY {t.W} {t.st} (Nat.add box.cfg.bias (Nat.shiftLeft (nat_lit 1) {2*t.st*t.E}))\n'
          f'    (facs.get fun e => powersY box.cut.M (unpackY {t.W} {t.st} 0 1) primes\n      {SH%"e"}) {SH%"w"}')
        else:L.append(f'def first : Nat → Nat := fun w =>\n  stored {t.W} {t.st} {t.su} (Nat.add box.cfg.bias (Nat.shiftLeft (nat_lit 1) {2*t.st*t.E}))\n'
          f'    (facs.get fun e => Nat.mod (powers (unpack {t.W} {t.st} {t.su} 0 1) primes {SH%"e"})\n      box.cut.M) {SH%"w"}')
        doc('The coefficient of a master, from the word of its multiplier.')
        L.append('def coeff (w : Nat) : Nat := Nat.land box.cfg.mask (first w)')
        doc('The masters, and their coefficients packed in numbers.')
        L.append(short('def masters : List (List Int × Nat) := ',[f"([{', '.join(map(str,n))}], coeff {salt(t.base[t.nT+j])})" for j,n in enumerate(s.M)],width=2000 if False else 98))
        return [hexa(l) for l in L]
