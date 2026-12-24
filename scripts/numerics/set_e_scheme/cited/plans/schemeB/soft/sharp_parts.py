"""Faces entering the sharp (W#) parts of the h,b,e group: Z = soft photon over the tree (F2), V = f2a-type faces (F2), raw and DR-reduced."""
import random
from face import *
from two_soft_test import reduce_soft
random.seed(3); d=random.randrange(P); M=random.randrange(P); fc=Face(d,{'h1':M})
Z=fc.graph([(0,)],[0,0],{0:'s'}); print('Z raw',{k:v for k,v in Z.items() if any(v.values())},' reduced',{o:reduce_soft(Z,d,o) for o in (0,-1,-2)})
for nm,r in (('V (f2a, soft 1)',{1:'s',0:'h1'}),('V (f2a, soft 0)',{0:'s',1:'h1'})):
    V=fc.graph([(0,),(0,1),(1,)],[0,1,0,1],r); print(nm,'raw structures',sorted(k for k,v in V.items() if any(v.values())),' reduced zero:',not any(reduce_soft(V,d,o) for o in (0,-1,-2)))
