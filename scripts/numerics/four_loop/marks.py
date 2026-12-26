#!/usr/bin/env python3
"""Independent checks of all probe insertions at orders seven and nine.
An ordinary mark splits an internal directed fermion edge. A contact mark
changes F_j to G_j. Keep odd parents until after insertion.
"""
from catalogue import ROOT, Graph, serialize, as_tsv, atlas
from sources import diagrams, trees, key, validate, decorate
from collections import Counter
import argparse

def parents(L):
    yield next(trees('Sigma',L)),0
    for ell in range(1,L+1):
        for h,c,a in diagrams('Sigma',ell):
            for g in decorate(h,c,a,'Sigma',ell,L):
                yield g,ell

def mark(g):
    open_path=set(g.cycles()[0])
    # Locations in the signatures use canonical breadth-first numbering.
    idx={x:i for i,x in enumerate(g.bfs())}
    for i in sorted(idx,key=idx.get):
        side='open' if i in open_path else 'cycle'
        if i in g.f and g.f[i]>=0:
            j=g.f[i]
            t=g.copy()
            v=t.new('A')
            t.f[i],t.f[v]=v,j
            t.edge(-1,v)
            yield t,side,'edge',idx[i],idx[j]
        if g.kind[i].startswith('F'):
            t=g.copy()
            t.kind[i]='G'+g.kind[i][1:]
            t.edge(-1,i)
            yield t,side,'contact',idx[i],idx[i]

def expand(L):
    fields=atlas.read('sources.tsv')
    ref={r['signature']:r for r in fields if r['source']=='Sigma'}
    if L==3:
        gamma={r['signature']:r for r in fields if r['source']=='Gamma'}
    else:
        gamma={r['signature']:r for r in atlas.read('graded.tsv')}
    used=set()
    parent_rows=[]
    marks=[]
    raw=[]
    for g,ell in parents(L):
        sign,parity=validate(g,'Sigma',ell,L)
        status='tree' if ell==0 else ('odd' if any(i%2 for i in parity) else 'even')
        s=serialize(key(g,'Sigma'))
        raw.append((s,g,ell,sign,parity,status))
    assert len(set(x[0] for x in raw))==len(raw)
    if L==3: assert set(x[0] for x in raw)==set(ref)
    for i,(s,g,ell,sign,parity,status) in enumerate(sorted(raw)):
        pid=ref[s]['id'] if L==3 else f'H{i+1:04d}'
        children=[]
        data=[]
        for t,side,kind,a,b in mark(g):
            sg,pr=validate(t,'Gamma',ell,L)
            assert sg==sign
            code=serialize(key(t,'Gamma'))
            assert code in gamma and code not in used
            used.add(code)
            row=gamma[code]
            tag=row.get('group') or row.get('status','')
            assert int(row['loops'])==ell and int(row['fermion_sign'])==sg
            assert (tag=='odd')==any(k%2 for k in pr)
            children.append(row['id'])
            data.append(dict(order=2*L+1,parent=pid,parent_state=status,
                    child=row['id'],child_group=tag,line=side,mark=kind,start=a,end=b))
        assert children
        marks.extend(data)
        parent_rows.append(dict(id=pid,order=2*L,status=status,loops=ell,vertices=len(g.kind),
                  closed=','.join(map(str,parity)),fermion_sign=sign,children=','.join(children),
                  surviving=sum(r['child_group']!='odd' for r in data),signature=s))
    assert used==set(gamma),(len(used),len(gamma))
    return parent_rows,marks

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    P,M=[],[]
    for L in (3,4):
        p,m=expand(L)
        print(f'{2*L} -> {2*L+1}   {len(p)} parents, {len(m)} marked children')
        print('Marks',dict(Counter((r['line'],r['mark']) for r in m)))
        print('Surviving children from odd parents',sum(r['parent_state']=='odd' and r['child_group']!='odd' for r in m))
        P+=p
        M+=m
    for name,rows in [('parents.tsv',P),('marks.tsv',M)]:
        path=ROOT/name
        if args.write: path.write_text(as_tsv(rows))
        assert path.read_text()==as_tsv(rows)
    print('Each vertex has one inverse mark. This does not prove a Ward identity.')

if __name__=='__main__':
    main()

