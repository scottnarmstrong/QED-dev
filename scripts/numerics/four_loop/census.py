#!/usr/bin/env python3
"""Independent bare and counterterm graph census, Python 3.10+ standard library.

Vertices are on a directed open path and oriented closed cycles. Each has one
photon half-edge, with -1 for the marked external photon. No reversal quotient.
A second route inserts the external photon into a self-energy graph.
This is a diagnostic finite calculation, not a proof about Lean's Wick model.
"""
from collections import Counter
from functools import lru_cache
import argparse
from pathlib import Path

def partitions(n, start=2):
    if not n:
        yield ()
    for k in range(start, n+1):
        for p in partitions(n-k, k):
            yield (k,)+p

@lru_cache(None)
def pairs(v):
    if not v:
        return ((),)
    return tuple(((v[0],v[i]),)+u for i in range(1,len(v))
                 for u in pairs(v[1:i]+v[i+1:]))

def lines(h,c):
    j = h
    for k in c:
        yield tuple(range(j, j+k))
        j += k

def fermions(h,c):
    for i in range(h-1):
        yield i,i+1
    for z in lines(h,c):
        yield from zip(z,z[1:]+z[:1])

def onepi(n, edges):
    # Tarjan's bridge test with edge indices, including parallel internal lines.
    adj = [[] for _ in range(n)]
    for k,(a,b) in enumerate(edges):
        adj[a].append((b,k))
        adj[b].append((a,k))
    seen = {}
    def visit(a, parent):
        lo = seen[a] = len(seen)
        for b,k in adj[a]:
            if k == parent:
                continue
            if b in seen:
                lo = min(lo,seen[b])
            else:
                s = visit(b,k)
                if s > seen[a]:
                    return n+1
                lo = min(lo,s)
        return lo
    return visit(0,None) == 0 and len(seen) == n

def canon(h,c,photons):
    # Fix the open path. Scan photon partners in discovery order. Each new cycle
    # is numbered from the first attachment, following the directed fermion line.
    adj = {}
    for a,b in photons:
        adj[a],adj[b] = b,a
    order = list(range(h))
    lab = dict(zip(order,order))
    lab[-1] = -1
    cycles = {v:z for z in lines(h,c) for v in z}
    lengths = []
    for a in order:
        b = adj[a]
        if b not in lab:
            z = cycles[b]
            lengths.append(len(z))
            i = z.index(b)
            for j in z[i:]+z[:i]:
                lab[j] = len(order)
                order.append(j)
    assert len(order) == h+sum(c)
    return h,tuple(lengths),tuple(lab[adj[i]] for i in order)

def enumerate_graphs(loops,vertex=True):
    n = 2*loops + int(vertex)
    graphs = set()
    for h in range(2,n+1):
        for c in partitions(n-h):
            fe = tuple(fermions(h,c))
            for p in pairs(tuple(range(-int(vertex),n))):
                if vertex and p[0][1] in (0,h-1):
                    continue
                if onepi(n,fe+p[int(vertex):]):
                    graphs.add(canon(h,c,p))
    return graphs

def odd(g):
    return any(k % 2 for k in g[1])

def insert(g):
    h,c,a = g
    p = [(i,j) for i,j in enumerate(a) if i<j]
    def mark(i,hh,cc):
        f = lambda v: v+int(v>=i)
        return canon(hh,cc,[(f(x),f(y)) for x,y in p]+[(-1,i)])
    for i in range(1,h):
        yield mark(i,h+1,c)
    for i,z in enumerate(lines(h,c)):
        for j in z:
            yield mark(j,h,c[:i]+(len(z)+1,)+c[i+1:])

def family(g):
    h,c,a = g
    if odd(g):
        return 'odd'
    if not c:
        return 'V'
    ext = a.index(-1)
    if ext >= h:
        if len(c)==2:
            return 'IV(a)'
        return {6:'IV(b)', 4:'IV(c)'}[c[0]]
    if h==7:
        return 'III'
    if h==5:
        if len(c)==2:
            return 'II(c)' if any(b>=h for b in a[h:]) else 'II(b)'
        return 'IV(d)' if all(b<h for b in a[h:]) else 'II(a)'
    assert h==3
    if len(c)==3:
        return 'I(a)'
    if len(c)==1:
        return 'I(d)'
    z, = [z for z in lines(h,c) if len(z)==4]
    return 'I(b)' if any(a[i] in z for i in z) else 'I(c)'

def reverse(g):
    h,c,a = g
    f = lambda i: h-1-i if 0 <= i < h else i
    return canon(h,c,[(f(i),f(j)) for i,j in enumerate(a) if i<j or j==-1])

def flip(g,mask):
    """Reverse just the selected cycles. Photon slot -1 denotes the probe."""
    h,c,a = g
    ids = list(range(len(a)))+[-1]
    for i,z in enumerate(lines(h,c)):
        if mask & (1<<i):
            for j,k in zip(z,z[::-1]):
                ids[j] = k
    return canon(h,c,[(ids[i],ids[j]) for i,j in enumerate(a) if i<j or j==-1])

def unorient(g):
    return min(flip(g,t) for t in range(1<<len(g[1])))

def parent_key(g):
    return min(unorient(g),unorient(reverse(g)))

def laporta(g):
    """Fig. 2 of arXiv:1704.06996. Collapse polarization blobs to photon lines."""
    f = family(g)
    if f == 'odd':
        return ''
    if f in ('I(a)','I(b)','I(c)','I(d)','IV(c)','IV(a)','IV(b)'):
        return 17 + ['I(a)','I(b)','I(c)','I(d)','IV(c)','IV(a)','IV(b)'].index(f)
    h,c,a = g
    m = a.index(-1)
    if f == 'IV(d)':
        return 24 if m in (1,3) else 25
    # Connected components after deleting the open fermion line have two ports.
    adj = [set() for _ in a]
    for i,j in fermions(h,c):
        if i>=h:
            adj[i].add(j)
            adj[j].add(i)
    for i,j in enumerate(a):
        if j != -1:
            adj[i].add(j)
    lr = [0,0]
    crossing = 0
    unseen = set(range(h))-{m}
    while unseen:
        comp = set()
        todo = [min(unseen)]
        while todo:
            v = todo.pop()
            if v not in comp:
                comp.add(v)
                todo.extend(adj[v]-comp)
        i,j = sorted(comp & unseen)
        unseen -= comp
        if i < m < j:
            crossing += 1
        else:
            lr[int(i>m)] += 1
    k = crossing, min(lr)
    if f == 'V':
        return {(1,0):1, (2,0):2, (1,1):3, (2,1):4, (3,0):5, (4,0):6}[k]
    if f == 'III':
        return {(1,0):7, (2,0):8, (3,0):9, (1,1):10}[k]
    return {'II(c)':10,'II(b)':12,'II(a)':14}[f]+crossing

def word(g):
    """Paired photon labels in order along an open electron line."""
    h,c,a = g
    assert not c
    letters = {}
    for i,j in enumerate(a):
        if i<j:
            letters[i]=letters[j]=chr(65+len(letters)//2)
        elif j==-1:
            letters[i]='*'
    return ''.join(letters[i] for i in range(h))

def subdiv(g):
    """Proper 1PI UV candidates, before any cancellations or soft limits.
    Use maximal internal lines for each consecutive set of fermion vertices.
    Removing one internal photon would already create two free photon legs.
    """
    h,c,a = g
    assert not c
    ans = []
    for lo in range(h):
        for hi in range(lo+1,h):
            if (lo,hi)==(0,h-1):
                continue
            legs = sum(not lo <= a[i] <= hi for i in range(lo,hi+1))
            if legs>1:
                continue
            if all(any(cut < a[i] <= hi for i in range(lo,cut+1))
                   for cut in range(lo,hi)):
                ans.append((lo,hi,legs))
    return ans

def overlap(xs):
    """An intersection, neither interval contained in the other."""
    return any(i<k<=j<l for i,j,_ in xs for k,l,_ in xs)

def profile(op,export,ids):
    import csv
    reps = sorted({min(g,reverse(g)) for g in op},key=word)
    rows = []
    for g in reps:
        mult = 1 if reverse(g)==g else 2
        ins = list(insert(g))
        subs = [subdiv(v) for v in ins]
        n = [len(z) for z in subs]
        ov = [overlap(z) for z in subs]
        rows.append([ids[g],word(g),mult,n.count(0),sum(ov),sum(n),
                     ','.join(map(str,n)),','.join(str(i+1) for i,q in enumerate(ov) if q),
                     ','.join(str(laporta(v)) for v in ins)])
    print('open-only proper UV candidates, histogram over 518 vertices:',
          sorted(Counter(len(subdiv(v)) for g in op for v in insert(g)).items()))
    print('open-only vertices with overlapping UV candidates:',
          sum(overlap(subdiv(v)) for g in op for v in insert(g)))
    print('parents without a proper UV candidate in the unmarked self-energy:',
          [word(g) for g in reps if not subdiv(g)])
    print('all seven insertions free of proper UV candidates:',
          [r[1] for r in rows if r[3]==7])
    if export:
        with Path(__file__).with_name('open_parents.tsv').open('w', newline='') as fp:
            w = csv.writer(fp,delimiter='\t',lineterminator='\n')
            w.writerow(['parent_id','word','multiplicity','primitive_children','overlap_children',
                        'sum_UV_counts','counts_by_slot','overlap_slots','laporta_by_slot'])
            w.writerows(rows)

def ct_count(ell, extra, mode):
    # One insertion at each gauge site or none. Ordered lists on internal edges.
    # Coefficient of z^extra. Each CT of level k costs z^(k+1).
    def series(choices):
        # 1/(1 - choices * z/(1-z))
        return [1]+[choices*(choices+1)**(i-1) for i in range(1,extra+1)]
    def product(p,q):
        return [sum(p[i]*q[j-i] for i in range(j+1)) for j in range(extra+1)]
    out = [1]+[0]*extra
    for slots,poly in ((2*ell+1,[1]*(extra+1)),(2*ell,series(1)),
                       (ell,series({'open':0,'merged':1,'orbits':2}[mode]))):
        for _ in range(slots):
            out = product(out,poly)
    return out[extra]

expected = {'I(a)':1, 'I(b)':6, 'I(c)':3, 'I(d)':15,
            'II(a)':36, 'II(b)':6, 'II(c)':12, 'III':150,
            'IV(a)':18, 'IV(b)':60, 'IV(c)':48, 'IV(d)':18, 'V':518}

def census(export=False):
    # Loop zero is a vertex (tree), not a self-energy graph.
    counts = [(1,0,1)]
    for n in range(1,5):
        bare = enumerate_graphs(n)
        direct = {g for g in bare if not odd(g)}
        parents = enumerate_graphs(n,False)
        image = {v:g for g in parents for v in insert(g)}
        assert bare == set(image)
        assert sum(len(g[2])-1 for g in parents) == len(bare)
        active = {image[g] for g in direct}
        o = {g for g in direct if not g[1]}
        op = {image[g] for g in o}
        assert all(reverse(g) in op for g in op)
        refl = sum(reverse(g)==g for g in op)
        counts.append((len(direct),len(bare)-len(direct),len(o)))
        print(f'L={n} vertices={len(bare)} even={len(direct)} odd={len(bare)-len(direct)} '
              f'open-only={len(o)} parents={len(parents)} active={len(active)} '
              f'open-parents={len(op)} mirror-fixed={refl} '
              f'open-up-to-mirror={(len(op)+refl)//2}')
        assert len(direct)==[1,1,7,72,891][n]
        assert len(o)==[1,1,6,50,518][n]
    assert Counter(map(family,direct)) == expected
    print('AHKN groups reproduced by direct enumeration and parent insertion:')
    print(' '.join(f'{k}={v}' for k,v in expected.items()))
    print('active parents with an odd cycle:',sum(map(odd,active)))
    print('active after quotient by closed cycle reversals:',len(set(map(unorient,active))))
    print('also quotient by reflection:',len(set(map(parent_key,active))))
    assert len(set(map(parent_key,active))) == 104
    blind = {g for g in bare if odd(g) and sum(g[1])%2==0}
    assert len(blind)==14 and all(g[1]==(3,3) for g in blind)
    assert (3,(3,3),(3,-1,6,0,7,8,2,4,5)) in blind
    assert {flip(g,1) for g in blind} == blind
    assert all(flip(flip(g,1),1)==g and flip(g,1)!=g for g in blind)
    print('odd cycles with even total:',len(blind),'first-cycle reversal pairs:',len(blind)//2)
    print('closure sizes (closed photon incidences) for odd graphs:',
          sorted(Counter(tuple(sorted(g[1])) for g in bare if odd(g)).items()))
    for n in (2,3,4):
        print(f'order e^{2*n+1}, bare loop order 0 through {n}')
        for m in ['open','merged','orbits','odd-orbits']:
            j = {'open':2,'odd-orbits':1}.get(m,0)
            row = [counts[l][j]*ct_count(l,n-l,m.removeprefix('odd-')) for l in range(n+1)]
            print(f'  {m}:',row,'sum',sum(row))
            if n==3 and m=='open':
                assert sum(row)==122
    print('closed-fermion-cycle histogram:',sorted(Counter(len(g[1]) for g in direct).items()))
    lc = Counter(map(laporta,direct))
    assert set(lc)==set(range(1,26))
    print('Laporta Fig. 2 groups:',[lc[i] for i in range(1,26)])
    ps = {g:i+1 for i,g in enumerate(sorted(set(map(parent_key,active))))}
    profile(op,export,ps)
    if export:
        with Path(__file__).with_name('graphs.tsv').open('w') as fp:
            print('family','laporta_set','parent_id','single_flip_partner_row','open_vertices','cycle_lengths','photon_partners',
                  'parent_open','parent_cycles','parent_photon_partners',sep='\t',file=fp)
            seq = sorted(bare, key=lambda g:(family(g),g))
            indices = {g:i+2 for i,g in enumerate(seq)}
            for g in seq:
                fields = [','.join(map(str,v)) if type(v)==tuple else str(v)
                          for v in g+image[g]]
                print(family(g),laporta(g),ps.get(parent_key(image[g]),""),
                      indices[flip(g,1)] if g in blind else "",*fields,sep='\t',file=fp)

if __name__=='__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--export',action='store_true')
    census(ap.parse_args().export)
