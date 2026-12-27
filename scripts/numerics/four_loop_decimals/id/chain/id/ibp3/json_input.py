"""Reads and writes relations in JSON form."""
from family import *
import json
def raw(L):
    M=Model(L)
    with open(f'system{L}.json') as f:v=json.load(f)
    assert v['sectors']==json.loads(json.dumps({a.k:a.A for a in M.S}))
    ids={k:(i,tuple(e)) for k,(i,e) in v['powers'].items()}
    assert v['qDotDq'].keys()==v['zero'].keys()==ids.keys()
    vacuum={str(a.k):(a.k,a.b) for a in M.S}
    def conv(r,keys):
        def poly(p):return C.from_dict({(i,j):x for i,j,x in p})
        return {keys[k]:poly(p) for k,p in r['r'].items()},poly(r['h'])
    return conv(v['trace'],ids),{ids[k]:conv(b,ids) for k,b in v['qDotDq'].items()},{ids[k]:conv(b,vacuum) for k,b in v['zero'].items()}
