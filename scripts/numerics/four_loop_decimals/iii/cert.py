"""Certificates for reductions by integration by parts: exact solution and compact form.

usage: python cert.py two_mass OUT.wire
       python cert.py DIR/NAME OUT.wire
The first form was used for the two-mass family of group I(d); its input is not in this directory.
The second one reads
  NAME.in   the operators, the sectors which vanish, and the target,
  NAME.eq   the relations to be used: index vector and number of the operator,
  NAME.sym  pairs of index vectors with equal integrals (optional).
The solution is found by exact elimination over Z[d, T, U] and checked exactly: q times the target
minus the combination of the masters minus the sum of the relations with their multipliers is zero.
OUT.wire is the input of emit.py. Needs python-flint.
"""
import os, sys, math, time, resource, json, heapq
from collections import Counter, defaultdict
from functools import cache
from math import prod
from pathlib import Path
from flint import fmpz_mpoly_ctx, ctx
ctx.threads = 1
sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
R = fmpz_mpoly_ctx.get(('d', 'T', 'U'))
d, T, U = R.gens()
unit = R.constant(1)
zero = R.constant(0)
t0 = time.monotonic()
def stats(*a):
    print(round(time.monotonic()-t0,2),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,*a,flush=True)
def nums(l):return tuple(map(int,l.split()))
def lines(f):return [nums(l) for l in f.read_text().splitlines()]
def read(path):
    """operators, zero sectors, target, relations, elimination steps"""
    if path=='two_mass':
        D=HERE/path
        f=open(D/'ops.txt')
        ops=[[nums(next(f)) for i in range(int(next(f)))] for _ in range(int(next(f)))]
        # a sector vanishes unless its lines lie in two of the classes {0,2}, {1,3}, {4}
        zeros=[int(sum([bool(j&5),bool(j&10),bool(j&16)])<2) for j in range(32)]
        a={}
        for l in (D/'target.txt').read_text().splitlines()[1:]:
            *n,i,j,k,c,b=map(int,l.split());assert b==1
            if not zeros[sector(tuple(n))]:add(a,tuple(n),d**i*T**j*U**k*c)
        pp=json.loads((D/'pivots.json').read_text())
        steps={tuple(k):list(map(tuple,st)) for k,n,i,st in pp}
        first=list(map(tuple,json.loads((D/'steps.json').read_text())))
        need=set(first)
        for k in reversed(steps):
            if k in need:need.update(steps[k])
        seeds=[(tuple(n),i,tuple(k)) for k,n,i,st in pp if tuple(k) in need]
        return ops,zeros,a,seeds,steps,first
    P=Path(path);f=open(P.with_suffix('.in'))
    ops=[[nums(next(f)) for i in range(int(next(f)))] for _ in range(int(next(f)))]
    zeros=nums(next(f));a={}
    for _ in range(int(next(f))):
        l=nums(next(f));add(a,l[:-3],d**l[-3]*T**l[-2]*l[-1])
    seeds=[(l[:-1],l[-1],None) for l in lines(P.with_suffix('.eq'))]
    if P.with_suffix('.sym').exists():seeds.extend((l[:9],l[9:],None) for l in lines(P.with_suffix('.sym')))
    return ops,zeros,a,seeds,None,None
def add(a,x,k):
    if k:
        u=a.get(x,zero)+k
        if u:a[x]=u
        elif x in a:del a[x]
@cache
def sector(n):
    return sum(1<<i for i,e in enumerate(n) if e>0)
SUMFIRST=os.environ.get('SUMFIRST')=='1'     # the order of start/certificate.py
# Index vectors which come first in their sector, so that they remain as masters where possible:
# the variable MASTERS of the environment, for example MASTERS=121111110,120111020.
MASTERS={tuple(map(int,w)) for w in os.environ.get('MASTERS','').split(',') if w}
@cache
def key(n):
    j=sector(n);b=j.bit_count();s=-sum(min(0,t) for t in n)
    if n in MASTERS:return b,j,-1,0,tuple(-i for i in n)
    if SUMFIRST:return b,sum(n)+2*s-b,j,s,tuple(-i for i in n)
    return b,j,sum(n)+2*s-b,s,tuple(-i for i in n)
def raw(ops,z,n,o):
    a={}
    for l in ops[o]:
        j,c,k=l[-3:]
        if j>=0 and not n[j]:continue
        m=tuple(x+y for x,y in zip(n,l))
        if z[sector(m)]:continue
        add(a,m,(unit,T,U)[k]*c*(d if j==-1 else n[j]))
    return a
def seed(ops,z,r):
    n,o=r
    if type(o)==tuple:return {n:unit,o:-unit}
    return raw(ops,z,n,o)
def gcds(v):
    g=None
    for u in v:
        if g is None:g=u
        else:g=g.gcd(u)
        if g.is_one():return unit
    return (g if g.leading_coefficient()>0 else -g) if g else unit
def divide(v,b):return v if b.is_one() else {k:q/b for k,q in v.items()}
def pivot(v,rows,trace,steps=None):
    # Record new = (b old - c previous) / g, with exact division.
    history=[]
    def steps_auto():
        q=max((k for k in v if k in rows),key=key,default=None)
        while q:
            yield q
            q=max((k for k in v if k in rows),key=key,default=None)
    for k in (steps if steps is not None else steps_auto()):
        r=rows[k];b=r[k];c=v.pop(k)
        if not b.is_one():
            g=b.gcd(c);b=b/g;c=c/g
            if not b.is_one():v={i:x*b for i,x in v.items()}
        for i,x in r.items():
            if i!=k:add(v,i,-x*c)
        g=gcds(v.values()) if (not b.is_one() or len(v)<3) else unit
        v=divide(v,g)
        history.append((k,b,c,g))
    if v and trace:
        g=gcds(v.values())
        v=divide(v,g)
        trace.append((history,g))
    return v,history
def bump(w,i,u,v):
    if not u:return
    if i in w:
        a,b=w[i];m=b.gcd(v)
        u=a*(v/m)+u*(b/m);v=(v/m)*b
        if not u:del w[i];return
    g=u.gcd(v);w[i]=(u/g,v/g)
def undo(hist,u,v,w):
    for i,b,c,g in reversed(hist):
        v=v*g
        bump(w,i,-c*u,v)
        u=u*b
        if not g.is_one() or not b.is_one():
            m=u.gcd(v);u=u/m;v=v/m
    return u,v
def clear(w):
    q=unit
    for u,v in w.values():q=q*(v/q.gcd(v))
    return q,{i:u*(q/v) for i,(u,v) in w.items()}
def solve(path):
    """target, denominator, masters, multipliers"""
    ops,z,target,seeds,steps,first=read(path)
    rows={};hist={};rules={}
    for t,(n,o,k) in enumerate(seeds):
        v=seed(ops,z,(n,o))
        r,st=pivot(v,rows,None,steps[k] if k else None)
        if not r:continue
        j=k or max(r,key=key)
        g=gcds(r.values())
        if r[j].leading_coefficient()<0:g=-g
        rows[j]=divide(r,g);hist[j]=(st,g);rules[j]=(n,o)
        if t%2000==0:stats('pivots',t,len(rows))
    v=target.copy();v[()]=-unit
    r,st=pivot(v,rows,None,first)
    q=-r.pop(());w={}
    u,V=undo(st,-unit,q,w);assert u==-V
    weights={}
    for j in reversed(rows):
        if j not in w:continue
        a,b=w.pop(j);h,g=hist[j]
        u,v=undo(h,a,b*g,w);bump(weights,rules[j],u,v)
    assert not w
    den,y=clear(weights)
    for a in r.values():
        f=q/q.gcd(a);den=den*(f/den.gcd(f))
    y={k:u*(den/v) for k,(u,v) in weights.items()}
    m={k:(a*den)/q for k,a in r.items()}
    # the exact check, independent of the elimination
    v={n:c*den for n,c in target.items()}
    for n,a in m.items():add(v,n,-a)
    for r,a in y.items():
        for n,c in seed(ops,z,r).items():add(v,n,-c*a)
    assert not v
    stats('identity checked: multipliers',len(y),'coefficients',sum(map(len,y.values())),'masters',len(m))
    return ops,z,target,den,m,y
def factor(q,y):
    # Strip out factors of q. Allow an arbitrary residual.
    f=q.gcd(y)
    a=y/f
    c=a.content()
    return f,a/c,int(c)
def size(p):
    return prod(int(k)+1 for k in p.degrees())*(max(abs(int(c)).bit_length() for c in p.coeffs())+1)
def order(rows,cost,mode=1,ok=lambda i,k:True):
    # Greedy peeling. Pay for a short multiplier when no singleton remains.
    # Row i may be solved for from column k only if ok(i,k).
    by=defaultdict(set)
    for i,row in enumerate(rows):
        for a in row:by[a].add(i)
    free=[];jobs=[];dead=set()
    pay=[];depth={};history={}
    def score(i):
        ds=Counter(len(by[k]) for k in rows[i])
        return (cost[i]**mode/(.01+ds[2]+.12*ds[3]+.01*ds[4]),i)
    def schedule(k):
        if len(by[k])==1:
            i=next(iter(by[k]))
            if ok(i,k):heapq.heappush(free,(history.get(k,-1),-cost[i],k,i))
    for k in by:schedule(k)
    pay=[score(i) for i in range(len(rows))]
    heapq.heapify(pay)
    def done(i,k):
        dead.add(i)
        jobs.append((i,k))
        depth[i]=history.get(k,-1)+1
        for a in rows[i]:
            history[a]=max(history.get(a,-1),depth[i])
            by[a].remove(i)
            schedule(a)
            if len(by[a])<=4:
                for j in by[a]:heapq.heappush(pay,score(j))
    while len(jobs)<len(rows):
        if free:
            _,u,k,i=heapq.heappop(free)
            if i in dead:continue
            done(i,k)
        else:
            z=heapq.heappop(pay);i=z[-1]
            if i in dead:continue
            if score(i)!=z:
                heapq.heappush(pay,score(i));continue
            done(i,None)
    jobs.sort(key=lambda ik:depth[ik[0]])
    return jobs,depth
def pack(n):
    assert all(-6<=j<10 for j in n)
    return sum((6+j)<<(4*i) for i,j in enumerate(n))
def zig(a):return 2*a if a>=0 else -2*a-1
def dense(p):
    # Signed digits with independent bias, lowest variable d.
    nx,ny,nz=[int(x)+1 for x in p.degrees()]
    assert 0<min(nx,ny,nz) and max(nx,ny,nz)<256
    w=1+max(abs(int(c)).bit_length() for c in p.coeffs())
    assert w<256
    b=(1<<(nx*ny*nz*w))-1
    u=b//((1<<w)-1)<<(w-1)
    for (x,y,z),v in p.terms():u+=int(v)<<(w*int(x+nx*(y+ny*z)))
    return w+(nx<<8)+(ny<<16)+(nz<<24)+(u<<32)
def code(p):
    a=[0]*4
    for k,v in p.terms():
        assert sum(k)<=1 and -32<=v<32
        a[0 if sum(k)==0 else 1+k.index(1)]=int(v)
    return sum((v+32)<<(6*i) for i,v in enumerate(a))
def encrow(n,r,c):
    assert len(r)<256 and all(0<=j<65536 and 0<=c[a]<256 for j,a in r)
    return pack(n)+(len(r)<<36)+sum((j+(c[a]<<16))<<(44+24*i) for i,(j,a) in enumerate(r))
def prep(name,sol):
    ops,z,v,q,m,y=sol
    rows=[seed(ops,z,r) for r in y]
    Y=list(y.values())
    fac=[factor(q,p) for p in Y]
    costs=[size(a)+80 for f,a,s in fac]
    jobs,dep=order(rows,costs,1)
    # All expensive coefficients are guesses until the column checks pass.
    # RHS rows are separate unit rows, one for each master and target term.
    base=[(q,a,1) for a in v.values()]+[factor(q,a) for a in m.values()]
    external=[(n,-unit) for n in v]+[(n,unit) for n in m]
    keys=[('T',n) for n in v]+[('M',n) for n in m]
    metadata=[(t,pack(n)) for t,n in keys]
    idx={};layers=defaultdict(list)
    for i,k in jobs:
        if k is None:
            idx[i]=len(base)
            base.append(fac[i])
        else:layers[dep[i]].append((i,k))
    for layer in sorted(layers):
        for i,k in layers[layer]:
            idx[i]=len(external)+len(idx)
    assert sorted(idx.values())==list(range(len(external),len(external)+len(y)))
    rowkeys=list(y)
    for i in sorted(idx,key=idx.get):
        n,o=rowkeys[i]
        metadata.append(('S',pack(n),pack(o)) if type(o)==tuple else ('I',pack(n),o))
    cols=defaultdict(list)
    for j,(n,a) in enumerate(external):cols[n].append((j,code(a)))
    for i,r in enumerate(rows):
        for n,a in r.items():cols[n].append((idx[i],code(a)))
    cc=Counter(c for row in cols.values() for i,c in row)
    codes=[c for c,_ in cc.most_common()]
    ids={c:i for i,c in enumerate(codes)}
    groups=[]
    for layer in sorted(layers):
        data=[]
        for i,k in layers[layer]:
            r=cols.pop(k)
            r.sort(key=lambda jc: -jc[0])
            assert r[0][0]==idx[i] and all(j<idx[layers[layer][0][0]] for j,c in r[1:])
            data.append(encrow(k,r,ids))
        groups.append(data)
    rest=[encrow(k,cols[k],ids) for k in sorted(cols)]
    vals=Y+[q*a for a in v.values()]+list(m.values())
    dims=[max(int(p.degrees()[j]) for p in vals)+1 for j in range(3)]
    HB=max(abs(int(x)).bit_length() for p in vals for x in p.coeffs());print('coefficient bits',HB,flush=True)
    fs={dense(q):0};bs=[]
    for f,a,s in base:
        u=fs.setdefault(dense(f),len(fs))
        assert u<65536;assert zig(s)<2**96,zig(s).bit_length()
        bs.append(u+(zig(s)<<16)+(dense(a)<<112))
    info=dict(name=name,hbits=HB,box=dims,codes=codes,factors=list(fs),base=bs,layers=groups,rest=rest,rows=metadata)
    print(name,'box',dims,'base',len(bs),'anchors',len(bs)-len(external),'factors',len(fs),'codes',len(ids),
          'layers',len(groups),'rest',len(rest),'all columns',sum(map(len,groups))+len(rest),'edges',sum(cc.values()),flush=True)
    return info
def decode_poly(a):
    w,i,j,k=[a>>(8*l)&255 for l in range(4)]
    d={}
    a>>=32
    for z in range(k):
        for y in range(j):
            for x in range(i):
                c=(a&((1<<w)-1))-(1<<(w-1));a>>=w
                if c:d[x,y,z]=c
    return R.from_dict(d)
def compress(info):
    C,f=decode_poly(info['factors'][0]).factor()
    primes=[a for a,n in f]
    new=[]
    for g in info['factors']:
        f=decode_poly(g)
        e=0
        for i,a in enumerate(primes):
            l=0
            while True:
                q,r=divmod(f,a)
                if r:break
                f=q;l+=1
            assert l<16
            e|=l<<(4*i)
        assert f.is_constant()
        s=int(f(0,0,0))
        assert zig(s)<2**64
        new.append(zig(s)+(e<<64))
    info['factors']=new;info['primes']=list(map(dense,primes))
    return info
if __name__=='__main__':
    path,out=sys.argv[1:3]
    info=compress(prep(Path(path).name,solve(path)))
    Path(out).write_text(json.dumps(info,separators=(',',':')))
    stats('written',out)
