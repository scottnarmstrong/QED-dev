"""F1 (and mass-inserted F2 is analogous) of the rainbow f2b with the on-shell mass term and the two-order soft term of f3h."""
import sys
k=sys.argv[1]; seed=int(sys.argv[2]); sys.argv=['x','b',k]
KIND=k
import h2,h4
from h4 import *
src_=open('low_m.py').read(); exec(src_[:src_.index('c,k=sys.argv')])
s4=__import__('inspect').getsource(h4.study4).replace(',6,8)',',len(f.L),6)'); exec(s4)
class FL(h2.FamL):
    def __init__(s,c,k_):
        import forest as fo_; old=fo_.setE; fo_.setE=lambda x:famx(c,k_)
        try: super().__init__('2'+c)
        finally: fo_.setE=old
f=FL('b',KIND); print('nu',f.nu)
A=UVel(f,(1,4)); P_=UVel(f,(0,1,3,4)); C=IRel(f,(0,),(3,)); E=IRel(f,(0,1),(3,4)); A.os=(1,4)
for l,F1,F2 in (('UV os',[(),(P_,),(A,),(P_,A)],[]),('UV os + C2',[(),(P_,),(A,),(P_,A)],[(),(A,)]),('UV os + E + C2',[(),(P_,),(A,),(P_,A),(E,),(A,E)],[(),(A,),(E,),(A,E)]),('UV os + E + C2, no AE',[(),(P_,),(A,),(P_,A),(E,)],[(),(A,),(E,)])):
    try: study4(f,F1,F2,C,l,seed=seed)
    except AssertionError as x_: print(l,'ASSERT',x_)
