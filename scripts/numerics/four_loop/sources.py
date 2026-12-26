#!/usr/bin/env python3
"""Three source inventories before their level-two trees are cleared.

Sigma has one external fermion pair and no photons. Gamma has one pair
and one photon. Pi has two distinguished exterior photons, first -1 then -2.
The external order is the order used by QED-dev. This is a planning check.
"""
from itertools import product
from collections import Counter
import argparse

from catalogue import (ROOT, Graph, DEGREE, as_tsv, serialize, fermion_arcs,
                       photons, lengths, edge_lists, joins)
from census import enumerate_graphs, lines, partitions, fermions, onepi, pairs

def normal_cycle(c,a):
    cycles={i:z for z in lines(0,c) for i in z}
    expand=[]
    sizes=[]
    def add(j):
        z=cycles[j]
        i=z.index(j)
        expand.extend(z[i:]+z[:i])
        sizes.append(len(z))
    add(a.index(-1))
    for i in expand:
        if a[i]>=0 and a[i] not in expand:
            add(a[i])
    assert len(expand)==len(a)
    ids={x:i for i,x in enumerate(expand)}
    ids.update({-2:-2,-1:-1})
    return 0,tuple(sizes),tuple(ids[a[i]] for i in expand)

def polarization(ell):
    n=2*ell
    found=set()
    for c in partitions(n):
        internal=tuple(fermions(0,c))
        for m in pairs(tuple(range(-2,n))):
            if m[0][1]==-1 or not onepi(n,internal+m[2:]):
                continue
            a={u:v for i,j in m for u,v in ((i,j),(j,i))}
            found.add(normal_cycle(c,tuple(a[i] for i in range(n))))
    return found

def diagrams(kind,ell):
    if kind=='Pi':
        return sorted(polarization(ell))
    return sorted(enumerate_graphs(ell,kind=='Gamma'))

def key(g,kind):
    nodes=len(g.kind)
    if kind=='Pi':
        vs=[g.p[-1,0][0]]
    else:
        vs=[g.f[-1]]
    for i in vs:
        for j in g.successors(i):
            if j>=0 and j not in vs:
                vs.append(j)
    assert len(vs)==nodes
    index={v:i for i,v in enumerate(vs)}
    def slot(i,s):
        v,t=g.p[i,s]
        return (0 if v==-1 else -1) if v<0 else 2+2*index[v]+t
    def successor(i):
        if i not in g.f: return None
        f=g.f[i]
        return 0 if f==-1 else index[f]+1
    return tuple((g.kind[i],successor(i),tuple(slot(i,j) for j in g.legs(i))) for i in vs)

def validate(g,kind,ell,target=3):
    nf,nA={'Pi':(0,2),'Gamma':(1,1),'Sigma':(1,0)}[kind]
    assert sum(DEGREE[k] for k in g.kind)==2*target+int(kind=='Gamma')
    fv={v for v,k in enumerate(g.kind) if k[0]!='D'}|set(range(-nf,0))
    pv={(v,j) for v in range(len(g.kind)) for j in g.legs(v)}|{(v,0) for v in range(-nA,0)}
    assert set(g.f)==set(g.f.values())==fv
    assert set(g.p)==set(g.p.values())==pv
    assert all(g.f[v]>=0 for v in range(-nf,0))
    assert all(g.p[v,0][0]>=0 for v in range(-nA,0))
    assert all(a!=b and g.p[b]==a for a,b in g.p.items())
    edges=[(i,j) for i,j in g.f.items() if min(i,j)>=0]
    edges.extend((u[0],v[0]) for u,v in g.p.items() if u<v and u[0]>=0)
    assert onepi(len(g.kind),edges)
    assert len(edges)-len(g.kind)+1==ell
    loops=g.cycles()[nf:]
    parity=tuple(sum(len(g.legs(i)) for i in z) for z in loops)
    return (-1)**len(loops),parity

def trees(kind,target=3):
    g=Graph()
    if kind=='Pi':
        for j in [0,1]:
            t=Graph()
            t.new('D'+str(target-1))
            t.wire((-1,0),(0,j))
            t.wire((-2,0),(0,1-j))
            yield t
        return
    g.new(('G' if kind=='Gamma' else 'F')+str(target-1))
    g.path([-1,0])
    if kind=='Gamma': g.edge(-1,0)
    yield g

def decorate(h,c,a,kind,ell,target=3):
    arcs=fermion_arcs(h,c)
    ph=photons(a)
    n=len(a)
    for pay in lengths(target-ell,n+len(arcs)+len(ph)):
        for fs in product(*(edge_lists(i,False) for i in pay[n:n+len(arcs)])):
            for ps in product(*(edge_lists(i,True) for i in pay[n+len(arcs):])):
                g=Graph()
                for k in pay[:n]:
                    g.new('G'+str(k-1) if k else 'A')
                if h:
                    g.f[-1]=h-1
                    g.f[0]=-1
                for i,v in enumerate(a):
                    if v<0: g.edge(v,i)
                for (i,j),seq in zip(arcs,fs,strict=True):
                    g.path([i]+[g.new('F'+str(t)) for t,_ in seq]+[j],False)
                for (i,j),seq in zip(ph,ps,strict=True):
                    tail=i,0
                    for t,s in seq:
                        v=g.new('D'+str(t))
                        g.wire(tail,(v,s))
                        tail=v,1-s
                    g.wire(tail,(j,0))
                yield g

def peel():
    """Remove the Schwinger host and expose the two photon legs."""
    labels={}
    for group,o,recipe in joins():
        if group not in ('I(c)','I(d)'): continue
        p=Graph()
        p.kind=o.kind[3:]
        p.f={i-3:j-3 for i,j in o.f.items() if i>=3}
        def new(v):
            if v==0: return -1
            if v==2: return -2
            assert v>=3
            return v-3
        p.p={(new(i),s):(new(j),t) for (i,s),(j,t) in o.p.items() if i>=0 and i!=1}
        code=key(p,'Pi')
        assert code not in labels
        labels[code]=(group,recipe)
    assert len(labels)==62
    return labels

def generate(target=3):
    assert target in (2,3)
    bridge=peel() if target==3 else {}
    out=[]
    for kind,tag in (('Sigma','S'),('Gamma','G'),('Pi','P')):
        vals={}
        if target==2:
            tag={'Sigma':'X','Gamma':'Y','Pi':'Z'}[kind]
        def add(g,l,geometry):
            sign,parity=validate(g,kind,l,target)
            q=key(g,kind)
            assert q not in vals
            state='tree' if l==0 else ('odd' if any(i%2 for i in parity) else 'input')
            group,link=bridge.get(q,('','')) if kind=='Pi' else ('','')
            if kind=='Pi' and target==3: assert bool(link)==(state!='odd')
            elif kind=='Gamma': assert q==g.key()
            vals[q]=dict(source=kind if target==3 else kind+'Two',status=state,loops=l,vertices=len(g.kind),
                         closed=','.join(map(str,parity)),fermion_sign=sign,
                         skeleton=geometry,group=group,recipe=link,signature=serialize(q))
        for t in trees(kind,target): add(t,0,'')
        for ell in range(1,target+1):
            for h,c,a in diagrams(kind,ell):
                for g in decorate(h,c,a,kind,ell,target):
                    add(g,ell,str(h)+'/'+','.join(map(str,c))+'/'+','.join(map(str,a)))
        ordered=sorted(vals.values(),key=lambda row:(row['status'],row['loops'],row['signature']))
        for i,y in enumerate(ordered):
            out.append(dict(id=f'{tag}{i+1:03d}',**y))
    assert len({r['recipe'] for r in out if r['recipe']})==len(bridge)
    return out

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    rows=generate()
    two=as_tsv(generate(2))
    if args.write: (ROOT/'lower.tsv').write_text(two)
    assert (ROOT/'lower.tsv').read_text()==two
    path=ROOT/'sources.tsv'
    if args.write: path.write_text(as_tsv(rows))
    assert path.read_text()==as_tsv(rows)
    for k in ('Sigma','Gamma','Pi'):
        print(k,dict(Counter((x['status'],x['loops']) for x in rows if x['source']==k)))
    print('The 62 two-photon keys equal all I(c) and I(d) insertions with the host removed.')
    print('Source counts are a diagnostic. Keep the odd and tree rows until their proofs.')

if __name__=='__main__':
    main()
