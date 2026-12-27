"""Writes system1/2/3.json."""
from system import *
import json
def encode(z):
    return [[int(i),int(j),int(x)] for (i,j),x in sorted(z.to_dict().items())]
def row(v):
    r,h=v
    return {'h':encode(h),'r':{desc(j):encode(x) for j,x in r.items()}}
for L in range(1,4):
 M=Model(L)
 t,A,F=raw(L)
 payload={'variables':['d','s'],'sectors':{a.k:a.A for a in M.S},
          'powers':{desc(i):i for i in A},
          'qDotDq':{desc(i):row(v) for i,v in A.items()},
          'zero':{desc(i):row(v) for i,v in F.items()},'trace':row(t)}
 with open(f'system{L}.json','w') as f:json.dump(payload,f,separators=(',',':'))
 print(L,len(A),len(blocks(A)),sum(len(r) for r,h in A.values()),sum(len(x) for r,h in A.values() for x in list(r.values())+[h]),sum(len(x) for x in list(t[0].values())+[t[1]]))
