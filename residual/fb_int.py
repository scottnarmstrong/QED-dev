import two_k
from two_k import *
def setup():
    b=load('2b','F2bV0p',SC2b); uA={1:1,3:1}; uD={0:-2,2:-1}
    return None,b,None,[Term(b,1,[],None),Term(b,-1,[uA],[(1,3),(0,2)]),Term(b,-1,[uD],[(1,3),(0,2)],soft=1),Term(b,1,[uA,uD],[(1,3),(0,2)],soft=1)]
two_k.setup=setup
src=open('two_int.py').read(); exec(src)
