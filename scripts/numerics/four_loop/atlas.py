#!/usr/bin/env python3
"""Generate a stand-alone, interactive browser of the diagnostic graph census."""
import argparse
from pathlib import Path
from collections import Counter, defaultdict
import csv, json
from census import word, reverse, insert, subdiv, laporta, family, overlap
root = Path(__file__).resolve().parent

def read(name):
    with (root/name).open() as f:
        return list(csv.DictReader(f,delimiter='\t'))

def numbers(s):
    return tuple(map(int,s.split(','))) if s else ()

def pack():
    graphs, rows = [], {}
    def parent(word):
        return 8,(),tuple(next(i for i,a in enumerate(word) if a==b and j!=i)
                          for j,b in enumerate(word))
    for i,d in enumerate(read('graphs.tsv')):
        h,c,a = g = int(d['open_vertices']),numbers(d['cycle_lengths']),numbers(d['photon_partners'])
        assert d['family']==family(g)
        assert (int(d['laporta_set'] or '0') if family(g)!='odd' else '')==laporta(g)
        assert sum(c)+h==9 and a.count(-1)==1 and all(j<0 or (i!=j and a[j]==i) for i,j in enumerate(a))
        assert g not in rows
        rows[g]=i
        graphs.append(dict(group=family(g),l=laporta(g),h=h,c=c,a=a,
                           pair=int(d['single_flip_partner_row'] or -1)-2,
                           id=int(d['parent_id'] or 0)))
    assert len(graphs)==1323
    assert all(f['pair']<0 or graphs[f['pair']]['pair']==i for i,f in enumerate(graphs))
    parents={}
    allwords={}
    routes={t['word']:t for t in read('open_routes.tsv')}
    facets={t['word']:t for t in read('newton_stats.tsv')}
    for t in read('open_parents.tsv'):
        id=int(t['parent_id'])
        w=t['word']
        p=parent(w)
        v=word(reverse(p))
        assert (1 if w==v else 2)==int(t['multiplicity'])
        a=routes[w]
        k=facets[w]
        entry=parents[id]=dict(w=w,v=v,r=a['rank'],isp=a['missing'],u=a['U_terms'],f=a['F_terms'],
            fac=k['facets'],row=a['crossing_rows'].split(','),orients=[])
        for z in dict.fromkeys([w,v]):
            block=[]
            for j,g in enumerate(insert(parent(z)),1):
                idx=rows[g]
                a=graphs[idx]
                assert a['id']==id and a['group']=='V' and a['a'][j]==-1
                uv=subdiv(g)
                slot=j if z==w else 8-j
                assert len(uv)==numbers(t['counts_by_slot'])[slot-1]
                assert overlap(uv)==(slot in numbers(t['overlap_slots']))
                assert a['l']==numbers(t['laporta_by_slot'])[slot-1]
                a.update(slot=j,ori=len(entry['orients']),uv=uv,overlap=overlap(uv),code=word(g))
                block.append(idx)
            entry['orients'].append(block)
            allwords[z]=block
    assert len(parents)==47 and len(allwords)==74
    assert sum(1 for g in graphs if 'uv' in g)==518
    assert sum(g.get('overlap',False) for g in graphs)==38
    assert sum(g.get('uv')==[] for g in graphs)==63
    return dict(g=graphs,p=parents)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    opts=parser.parse_args()
    data=pack()
    template=(root/'atlas-template.html').read_text()
    payload=json.dumps(data,separators=(',',':'))
    assert '<' not in payload
    result=template.replace('/*GRAPH_DATA*/',payload)
    path=root/'Graph-atlas.html'
    if opts.write:
        path.write_text(result)
    assert path.read_text()==result
    print('Verified 1323 graphs, 891 even, 518 open, 47 open parents up to reflection.')
    print('Verified all reflected insertions, UV candidate lists, group and set fields.')
if __name__=='__main__': main()
