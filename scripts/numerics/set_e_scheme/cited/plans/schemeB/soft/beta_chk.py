import random
from face2 import *
from lap2 import Lap
random.seed(23); d,M1,M2=(random.randrange(P) for _ in range(3)); fc=Face2(d,M1,M2)
L=Lap(d,M1,M2); L.build(6,5)
R={0:'s',1:'h1',2:'h2'}
for nm,seg,vert in (('i',[(0,),(0,1),(0,1,2),(0,2),(0,)],[0,1,2,1,2,0]),('j',[(0,),(0,1),(0,1,2),(0,1),(0,)],[0,1,2,2,1,0])):
    for mp in ({0},{4},{1,2,3}):
        f=fc.graph(seg,vert,R,mupos=mp)
        print(nm,'mu in',mp,{k:(sum(1 for x in v.values() if x),len(L.red({q:x for q,x in v.items() if x}))) for k,v in f.items()})
