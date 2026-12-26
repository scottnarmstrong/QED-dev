#!/usr/bin/env python3
"""Generate a finite work inventory for the order-nine electron vertex.

Every line represents a directed graph with explicit counterterm grades
and explicit slots. The inventory and its group assignments are diagnostics.
Its membership, exhaustiveness and physical weights need Lean proofs.
No external packages. Run after census.py.
"""
import argparse
from collections import Counter
from csv import DictReader, DictWriter
from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from io import StringIO
import re
from census import enumerate_graphs, lines, family, odd, ct_count, expected, onepi
import mixed_rows
import atlas

ROOT = Path(__file__).resolve().parent
GROUPS = tuple(expected)
GRADED = dict(zip(GROUPS, [27,54,9,53,153,54,153,825,54,108,78,18,1512]))
# D stands for a photon counterterm here. Its two distinguished ports
# are both retained. F and G are fermion and charge counterterms.
DEGREE = {'A': 1, **{k+str(d): 2*(d+1)+(k=='G') for k in 'FGD' for d in range(4)}}

@lru_cache(None)
def lengths(budget, n):
    """Weak compositions. Each unit represents two powers of the charge."""
    if not n:
        return ((),) if budget==0 else ()
    return tuple((k,)+p for k in range(budget+1)
                 for p in lengths(budget-k,n-1))

@lru_cache(None)
def edge_lists(k, photon):
    if not k:
        return ((),)
    return tuple(((j-1,s),)+v
                 for j in range(1,k+1) for s in range(1+photon)
                 for v in edge_lists(k-j,photon))

def fermion_arcs(h,c):
    """Directed fermions go from h-1 to 0 on the open line."""
    out = [(i,i-1) for i in range(h-1,0,-1)]
    for z in lines(h,c):
        out.extend(zip(z,z[1:]+z[:1]))
    return tuple(out)

def photons(a):
    return tuple((i,j) for i,j in enumerate(a) if i < j)

class Graph:
    """Slots are (vertex,slot), the probe is (-1,0), and sigma uses -1."""
    def __init__(self):
        self.kind=[]
        self.f={}
        self.p={}

    def copy(self):
        out=Graph()
        out.kind=self.kind.copy()
        out.f=self.f.copy()
        out.p=self.p.copy()
        return out

    def new(self,kind):
        i=len(self.kind)
        self.kind.append(kind)
        return i

    def path(self,path,closed=True):
        for i,j in zip(path,path[1:]+(path[:1] if closed else [])):
            assert i not in self.f
            self.f[i]=j

    def wire(self,a,b):
        assert a!=b and a not in self.p and b not in self.p
        self.p[a]=b
        self.p[b]=a

    def edge(self,i,j):
        self.wire((i,0),(j,0))

    def legs(self,i):
        return range({'A':1,'D':2,'G':1,'F':0}[self.kind[i][0]])

    def successors(self,i):
        return ([self.f[i]] if i in self.f else [])+[self.p[i,j][0] for j in self.legs(i)]

    def bfs(self):
        # Starting with the internal partner of the fermion port, read its
        # fermion successor before its photon partners, ordered by slot.
        seen=[self.f[-1]]
        for i in seen:
            for j in self.successors(i):
                if j!=-1 and j not in seen:
                    seen.append(j)
        assert len(seen)==len(self.kind)
        return seen

    def key(self):
        vs=self.bfs()
        index={j:i for i,j in enumerate(vs)}
        index[-1]=-1
        def code(j,s):
            k,t=self.p[j,s]
            return 2*(index[k]+1)+t
        return tuple((self.kind[j],1+index[self.f[j]] if j in self.f else None,
                      tuple(code(j,s) for s in self.legs(j))) for j in vs)

    def check(self,order):
        assert sum(DEGREE[k] for k in self.kind)==order
        assert self.f[-1]>=0 and self.p[-1,0][0]>=0
        fv={i for i,k in enumerate(self.kind) if k[0]!='D'}|{-1}
        pv={(i,j) for i in range(len(self.kind)) for j in self.legs(i)}|{(-1,0)}
        assert set(self.f)==fv==set(self.f.values())
        assert set(self.p)==pv==set(self.p.values())
        assert all(a!=b and self.p[b]==a for a,b in self.p.items())
        edges=[(i,j) for i,j in self.f.items() if i>=0 and j>=0]
        edges.extend((a[0],b[0]) for a,b in self.p.items() if a<b and a[0]>=0)
        assert onepi(len(self.kind),edges)
        return len(edges)+1-len(self.kind)

    def cycles(self):
        unseen=set(self.f)
        out=[]
        while unseen:
            v=min(unseen)
            path=[]
            while v in unseen:
                unseen.remove(v)
                path.append(v)
                v=self.f[v]
            assert v==path[0]
            out.append(path)
        return out

    def flip_one(self):
        # An arrival from the open component fixes which odd component
        # to reverse. With two odd cycles use the first touched from it.
        cycles=self.cycles()
        choices=[z for z in cycles[1:] if sum(len(self.legs(i)) for i in z)%2]
        if not choices:
            return None
        order=self.bfs()
        z=min(choices,key=lambda piece:min(order.index(i) for i in piece))
        out=self.copy()
        for i in z:
            out.f[self.f[i]]=i
        return out

    def open_only(self):
        return len(self.cycles())==1 and not any(k[0]=='D' for k in self.kind)

    def projection(self):
        # Reconstruct an undecorated graph in the atlas convention.
        assert all(k=='A' for k in self.kind)
        loops=self.cycles()
        path=list(reversed(loops[0][1:]))
        h=len(path)
        lookup={v:c for c in loops[1:] for v in c}
        sizes=[]
        for i in path:
            j=self.p[i,0][0]
            if j!=-1 and j not in path:
                c=lookup[j]
                s=c.index(j)
                path+=c[s:]+c[:s]
                sizes.append(len(c))
        assert len(path)==len(self.kind)
        signs={v:i for i,v in enumerate(path)}
        signs[-1]=-1
        return h,tuple(sizes),tuple(signs[self.p[i,0][0]] for i in path)

def serialize(k):
    return '|'.join(t+':'+('' if f is None else str(f))+':'+','.join(map(str,p)) for t,f,p in k)

def decode(s):
    o=Graph()
    rows=[x.split(':') for x in s.split('|')]
    o.kind=[k for k,_,_ in rows]
    o.f[-1]=0
    for i,(k,f,p) in enumerate(rows):
        if f:
            o.f[i]=int(f)-1
        if p:
            for j,val in enumerate(map(int,p.split(','))):
                a,b=(i,j),(val//2-1,val%2)
                if a not in o.p:
                    o.wire(a,b)
                assert o.p[a]==b
    assert serialize(o.key())==s
    return o

def build(skeleton,pay,fseq,pseq):
    h,c,a=skeleton
    n=len(a)
    o=Graph()
    for i in range(n):
        o.new('G'+str(pay[i]-1) if pay[i] else 'A')
    o.f[-1]=h-1
    o.f[0]=-1
    o.edge(-1,a.index(-1))
    for (i,j),xs in zip(fermion_arcs(h,c),fseq,strict=True):
        o.path([i]+[o.new('F'+str(k)) for k,_ in xs]+[j],False)
    for (i,j),xs in zip(photons(a),pseq,strict=True):
        tail=i,0
        for k,s in xs:
            v=o.new('D'+str(k))
            o.wire(tail,(v,s))
            tail=v,1-s
        o.wire(tail,(j,0))
    return o

def decorate(g,ell,L):
    """Decorate only internal propagators. Exterior insertions would be bridges."""
    n=2*ell+1
    for pay in lengths(L-ell,2*n-1+ell):
        for f in product(*(edge_lists(i,False) for i in pay[n:2*n-1])):
            for p in product(*(edge_lists(i,True) for i in pay[2*n-1:])):
                yield build(g,pay,f,p),pay[:n],f,p

@dataclass
class Row:
    graph: Graph
    skeleton: tuple
    loops: int
    group: str
    decoration: str
    join: str=''
    identity: str=''

def classify(g,l,w,f,p):
    """First classifier via the skeleton and the location of each extra grade."""
    h,c,a=g
    if odd(g):
        return 'odd'
    if l==4:
        return family(g)
    opened=sum(w[:h])+sum(sum(k+1 for k,_ in xs) for xs in f[:h-1])
    closed=sum(w[h:])+sum(sum(k+1 for k,_ in xs) for xs in f[h-1:])
    ds=[(link,k) for link,xs in enumerate(p) for k,_ in xs]
    assert l+opened+closed+sum(k+1 for _,k in ds)==4
    if not c:
        if not ds:
            return 'V'
        if l+opened==3:
            return 'III'
        if l+opened==2:
            if len(ds)==1:
                return 'II(a)'
            return 'II(c)' if ds[0][0]==ds[1][0] else 'II(b)'
        assert l==1
        return {1:'I(d)',2:'I(b)',3:'I(a)'}[len(ds)]
    if a.index(-1)>=h:
        assert l==3 and c==(4,) and h==3
        return 'IV(a)' if ds else ('IV(b)' if closed else 'IV(c)')
    if l==2:
        assert c==(2,)
        if opened:
            return 'III' if opened==2 else ('II(a)' if closed else 'II(c)')
        if closed==2:
            return 'I(d)'
        return 'I(a)' if len(ds)==2 else 'I(b)'
    assert l==3
    if h==5:
        if opened: return 'III'
        if closed: return 'II(a)'
        i,j=photons(a)[ds[0][0]]
        return 'II(b)' if i<h and j<h else 'II(c)'
    if c==(2,2):
        return 'I(a)' if ds else ('I(b)' if closed else 'II(c)')
    assert c==(4,) and h==3
    if opened: return 'II(a)'
    if closed: return 'I(d)'
    i,j=photons(a)[ds[0][0]]
    return 'I(c)' if i>=h and j>=h else 'I(b)'

def graphs_at(l):
    return [(1,(),(-1,))] if l==0 else sorted(enumerate_graphs(l))

def inventory():
    rows={}
    for l in range(5):
        by=Counter()
        for g in graphs_at(l):
            for graph,w,fs,ps in decorate(g,l,4):
                assert graph.check(9)==l
                key=graph.key()
                assert key not in rows
                label=classify(g,l,w,fs,ps)
                assert graph.open_only()==(label=='V')
                desc=['G%d.%d'%(i,v-1) for i,v in enumerate(w) if v]
                desc+=['F%d.%d.%d'%(i,j,k) for i,x in enumerate(fs) for j,(k,_) in enumerate(x)]
                desc+=['D%d.%d.%d.%d'%(i,j,k,s) for i,x in enumerate(ps) for j,(k,s) in enumerate(x)]
                rows[key]=Row(graph,g,l,label,','.join(desc))
                by[odd(g)]+=1
                if l==4:
                    assert graph.projection()==g
        for b in [False,True]:
            assert by[b]==sum(odd(g)==b for g in graphs_at(l))*ct_count(l,4-l,'orbits')
    assert Counter(r.group for r in rows.values() if r.group!='odd')==GRADED
    assert sum(r.group=='odd' for r in rows.values())==1166
    return rows

# Second construction. Construct a primitive outer object with marked photon
# edges and join independent two-point components. IV uses direct attachments.
from census import pairs
from itertools import permutations
from math import comb

def pi_pieces(target, name):
    if name in ('D0','D1','T0','T1','U0','U1'):
        lev='DTU'.index(name[0])
        j=target.new('D'+str(lev))
        s=int(name[1])
        return (j,s),(j,1-s)
    shape=pieces()[name]
    kinds,end,internal=shape
    cycle=[target.new(k) for k in kinds]
    target.path(cycle)
    for a,b in internal:
        target.edge(cycle[a],cycle[b])
    return (cycle[0],0),(cycle[end],0)

P2 = ('B','D0','D1')
P4 = ('VA','VB','VC','G0','G1','F0','F1','T0','T1')
P6 = tuple(['U0','U1']+['H%02d'%i for i in range(15)]+
           ['J%02d'%i for i in range(24)]+['K%02d'%i for i in range(12)])

@lru_cache(None)
def pieces():
    dst={}
    for k,(s,w,ph) in mixed_rows.SHAPES.items():
        if s=='d':
            continue
        dst[k]=([dict(g='A',c='G0',f='F0')[t] for t in s],w,[ph] if ph else [])
    for k,ns,names,budget in [('J',4,('VA','VB','VC'),1),('K',2,('B',),2)]:
        count=0
        for name in names:
            _,w,ph=dst[name]
            for pay in lengths(budget,2*ns):
                for fs in product(*(edge_lists(x,False) for x in pay[ns:])):
                    types=[]
                    relabel={}
                    for i,f in enumerate(fs):
                        relabel[i]=len(types)
                        types.append('A' if pay[i]==0 else 'G'+str(pay[i]-1))
                        types.extend('F'+str(v) for v,s in f)
                    dst[k+'%02d'%count]=(types,relabel[w],[(relabel[i],relabel[j]) for i,j in ph])
                    count+=1
        assert count=={'J':24,'K':12}[k]
    count=0
    for i in range(1,6):
        for ph in pairs(tuple(j for j in range(1,6) if j!=i)):
            dst['H%02d'%count]=(['A']*6,i,ph)
            count+=1
    assert count==15
    return dst

def splice(o,edge,names):
    obj=o.copy()
    s,t=edge
    assert s>=0 and t>=0
    a,b=(s,0),(t,0)
    assert obj.p.pop(a)==b and obj.p.pop(b)==a
    for name in names:
        entry,out=pi_pieces(obj,name)
        obj.wire(a,entry)
        a=out
    obj.wire(a,b)
    return obj

def outer_decorations(ell):
    """Enumerate the open line directly from positive costs in order along it."""
    for n in range(1,2*ell+2):
        for small in lengths(2*ell+1-n,n):
            sites=[i for i,v in enumerate(small) if v%2==0]
            for probe in sites:
                for ph in pairs(tuple(i for i in sites if i!=probe)):
                    if not onepi(n,list(zip(range(n-1),range(1,n)))+list(ph)):
                        continue
                    o=Graph()
                    for v in small:
                        o.new('A' if v==0 else
                              ('G'+str(v//2-1) if v%2==0 else 'F'+str(v//2)))
                    o.path([-1]+list(reversed(range(n))))
                    o.edge(-1,probe)
                    for i,j in ph:
                        o.edge(i,j)
                    assert o.check(2*ell+1)==len(ph)
                    yield o,ph

def box_graph(h,z,op,legs,other):
    o=Graph()
    for _ in range(h+z):
        o.new('A')
    o.path([-1]+list(reversed(range(h))))
    o.path(list(range(h,h+z)))
    o.edge(-1,op)
    for i,j in list(legs)+list(other):
        o.edge(i,j)
    return o

def boxes():
    """Light-by-light. Fix the closed-cycle root before permuting its ports."""
    for j,z in enumerate(permutations((4,5,6))):
        legs=list(enumerate(z))
        base=box_graph(3,4,3,legs,[])
        assert base.check(7)==3
        for r,leg in enumerate(legs):
            for name in P2:
                yield 'IV(a)',splice(base,leg,[name]),f'L{j}/p{r}/{name}'
        for i in range(7):
            which='IV(c)' if i<3 else 'IV(b)'
            o=base.copy()
            o.kind[i]='G0'
            yield which,o,f'L{j}/G{i}'
            if i!=0:
                o=base.copy()
                t=o.f[i]
                v=o.new('F0')
                o.f[i],o.f[v]=v,t
                yield which,o,f'L{j}/F{i}'
    for j,z in enumerate(permutations(range(4,9),3)):
        a,b=sorted(set(range(4,9))-set(z))
        yield 'IV(b)',box_graph(3,6,3,list(enumerate(z)),[(a,b)]),f'in{j:02d}'
    for j,z in enumerate(permutations(range(5),3)):
        a,b=sorted(set(range(5))-set(z))
        if (a,b) in ((0,1),(3,4)):
            continue
        yield 'IV(c)',box_graph(5,4,5,list(zip(z,(6,7,8))),[(a,b)]),f'out{j:02d}'
    for x in (1,2,3):
        for j,z in enumerate(permutations((6,7,8))):
            leg=list(zip([i for i in range(5) if i!=x],(5,)+z))
            yield 'IV(d)',box_graph(5,4,x,leg,[]),f'cross{x}.{j}'

def joins():
    for i,(o,ph) in enumerate(outer_decorations(4)):
        yield 'V',o,f'O4.{i:04d}'
    s,ph=next((s,ph) for s,ph in outer_decorations(1) if ph)
    assert ph==((0,2),)
    for xs in product(P2,repeat=3):
        yield 'I(a)',splice(s,ph[0],xs),'S/'+'.'.join(xs)
    for _,l,r in mixed_rows.options():
        yield 'I(b)',splice(s,ph[0],[l,r]),f'S/{l}.{r}'
    for name,b in product(P4[:3],P2):
        o=splice(s,ph[0],[name])
        (i,j),=pieces()[name][2]
        yield 'I(c)',splice(o,(i+3,j+3),[b]),f'S/{name}({b})'
    for name in P6:
        yield 'I(d)',splice(s,ph[0],[name]),'S/'+name
    for i,(o,ph) in enumerate(outer_decorations(2)):
        for j,e in enumerate(ph):
            base=f'O2.{i:02d}/p{j}/'
            for name in P4:
                yield 'II(a)',splice(o,e,[name]),base+name
            for l,r in product(P2,repeat=2):
                yield 'II(c)',splice(o,e,[l,r]),base+l+'.'+r
        if len(ph)==2:
            for l,r in product(P2,repeat=2):
                yield 'II(b)',splice(splice(o,ph[0],[l]),ph[1],[r]),f'O2.{i:02d}/p01/{l}.{r}'
    for i,(o,ph) in enumerate(outer_decorations(3)):
        for j,e in enumerate(ph):
            for name in P2:
                yield 'III',splice(o,e,[name]),f'O3.{i:03d}/p{j}/{name}'
    yield from boxes()

def verify(rows):
    names=set()
    for group,o,recipe in joins():
        key=o.key()
        assert key in rows,(group,recipe,key)
        r=rows[key]
        assert r.group==group and not r.join,(r.group,group,r.join,recipe,key)
        assert o.check(9)==r.loops
        assert recipe not in names,(recipe,group)
        names.add(recipe)
        r.join=recipe
    assert len(names)==3098
    for key,row in rows.items():
        assert (row.group=='odd')==(not row.join)
        assert decode(serialize(key)).check(9)==row.loops
        rev=row.graph.flip_one()
        if rev:
            assert row.group=='odd' and rev.key()!=key and rev.key() in rows
            assert rows[rev.key()].graph.flip_one().key()==key
        else:
            assert row.group!='odd'
    return rows

def group_code(group):
    return group.replace('(','').replace(')','')

def labels():
    rows=verify(inventory())
    fields=atlas.read('graphs.tsv')
    def indices(k): return tuple(map(int,k.split(','))) if k else ()
    raw={(int(x['open_vertices']),indices(x['cycle_lengths']),indices(x['photon_partners'])):
         i for i,x in enumerate(fields)}
    counter=Counter()
    for key,row in sorted(rows.items(),key=lambda t:(t[1].group,t[1].join,serialize(t[0]))):
        if row.loops==4:
            row.identity='D%04d'%(raw[row.skeleton]+1)
        else:
            t='X' if row.group=='odd' else 'C'
            counter[t]+=1
            row.identity=t+'%04d'%counter[t]
    assert counter==dict(C=2207,X=734)
    assert len({r.identity for r in rows.values()})==len(rows)
    vs=[]
    for k,row in sorted(rows.items(),key=lambda item:item[1].identity):
        bare=row.loops==4
        i=raw[row.skeleton] if bare else None
        meta=fields[i] if bare else {}
        if bare:
            assert meta['family']==row.group
        feat=row.graph
        inv=feat.flip_one()
        z=serialize(k)
        assert decode(z).key()==k
        h,c,p=row.skeleton
        sizes=','.join(map(str,c))
        sk=str(h)+'/'+sizes+'/'+','.join(map(str,p))
        # Fermionic permutations count one sign per closed component.
        flag=('cancel' if inv else 'pair' if row.group in ('I(a)','I(b)')
              else 'open' if row.group=='V' else 'other')
        vs.append(dict(id=row.identity,group=row.group,branch=flag,
                       loops=row.loops,vertices=len(k),fermion_sign=(-1)**len(c),
                       bare_row=i+2 if bare else '',parent=meta.get('parent_id',''),
                       laporta=meta.get('laporta_set',''),recipe=row.join,
                       skeleton=sk,insertions=row.decoration,signature=z,
                       reversal=rows[inv.key()].identity if inv else ''))
    assert Counter(r['branch'] for r in vs)==dict(cancel=1166,pair=81,open=1512,other=1505)
    assert Counter(r['group'] for r in vs if r['branch']!='cancel')==GRADED
    return vs

def as_tsv(rows):
    buf=StringIO(newline='')
    out=DictWriter(buf,list(rows[0]),delimiter='\t',lineterminator='\n')
    out.writeheader()
    out.writerows(rows)
    return buf.getvalue()

def report(vs):
    rows=[]
    for g in (*GROUPS,'odd'):
        v=[r for r in vs if r['group']==g]
        b=[r for r in v if r['loops']==4]
        assert len(b)==expected.get(g,432)
        count=lambda cond:sum(cond(r) for r in v)
        rows.append(dict(group=g,all_rows=len(v),bare=len(b),ct=len(v)-len(b),
                  **{f'loop_{k}':count(lambda r:r['loops']==k) for k in range(5)},
                  **{f'N_{k}':count(lambda r:r['vertices']==k) for k in range(1,10)},
                  mixed_grade=count(lambda r:any(t in r['signature'] for t in
                    ('G1:','F1:','F2:','G2:','G3:','D2:')))))
    return rows

def negative_controls(vs):
    by={v['id']:v for v in vs}
    assert by['D0001']['recipe']=='S/B.B.B'
    assert {by['D%04d'%i]['recipe'] for i in range(2,8)}=={
        'S/'+l+'.'+r for k,l,r in mixed_rows.options() if k[1]==0 and k[2]<3}
    representatives=[r for r in vs if r['branch']=='cancel']
    assert len({r['reversal'] for r in representatives})==1166
    for r in representatives:
        assert by[r['reversal']]['reversal']==r['id']
    # Detect the 14 bare paired triangles unrecognized by total parity.
    blind=[r for r in representatives if r['loops']==4 and
          sum(map(int,r['skeleton'].split('/')[1].split(',')))%2==0]
    assert len(blind)==14 and all(by[r['reversal']] in blind for r in blind)
    for r in vs:
        o=decode(r['signature'])
        assert o.check(9)==r['loops']
        assert (-1)**(len(o.cycles())-1)==r['fermion_sign']
        assert (o.flip_one() is None)==(r['branch']!='cancel')
    # Slot reversal must stay visible.
    keys={r['signature'] for r in vs}
    example=next(r for r in vs if r['recipe']=='S/D0.D0.D0')
    o=decode(example['signature'])
    j=o.kind.index('D0')
    a,b=o.p[j,0],o.p[j,1]
    o.p[j,0],o.p[j,1]=b,a
    o.p[a],o.p[b]=(j,1),(j,0)
    assert serialize(o.key())!=example['signature'] and serialize(o.key()) in keys

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    opt=ap.parse_args()
    vs=labels()
    negative_controls(vs)
    for name,rows in [('graded.tsv',vs),('groups.tsv',report(vs))]:
        payload=as_tsv(rows).encode()
        path=ROOT/name
        if opt.write: path.write_bytes(payload)
        assert path.read_bytes()==payload
        print(f'{name}  {len(rows)} records  {sha256(payload).hexdigest()}')
    print('Decoration vs explicit insertions agree on 3098 signed graphs before splitting CT sources.')
    print('Checked 1166 additional odd rows, 583 reversal pairs, 14 bare double triangles.')
    print('Pair 81 = 7+74. Open 1512 = 518+994. Other 1505 = 366+1139.')
    print('These are diagnostic graph comparisons. No analytic hypothesis is discharged by them.')

if __name__=='__main__':
    main()

