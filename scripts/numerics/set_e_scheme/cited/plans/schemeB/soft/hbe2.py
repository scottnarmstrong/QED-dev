"""Validation of face2 + lap2: the h+b+e cancellation redone with the coupled engine (k_perp averaging, two-loop IBP)."""
import random,sys,time
from face2 import *
from lap2 import Lap
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 11)
d,M1,M2=(random.randrange(P) for _ in range(3))
def run(fc,sw):
    A,B=('h2','h1') if sw else ('h1','h2'); MA,MB=(M2,M1) if sw else (M1,M2)
    cA,cB=sig_int(d,MA,A),sig_int(d,MB,B); out=defaultdict(lambda:defaultdict(int))
    fadd(out,fc.graph([(0,),(0,1),(0,),(0,2),(0,)],[0,1,1,2,2,0],{0:'s',1:A,2:B}))
    fadd(out,fscale(fc.graph([(0,),(0,),(0,2),(0,)],[0,'I',2,2,0],{0:'s',2:B}),cA))
    fadd(out,fscale(fc.graph([(0,),(0,1),(0,),(0,)],[0,1,1,'I',0],{0:'s',1:A}),cB))
    fadd(out,fscale(fc.graph([(0,),(0,),(0,)],[0,'I','I',0],{0:'s'}),imul(cA,cB)))
    fadd(out,fc.graph([(0,),(0,1),(1,),(1,2),(1,)],[0,1,0,2,2,1],{1:'s',0:A,2:B}))
    fadd(out,fscale(fc.graph([(0,),(0,1),(1,),(1,)],[0,1,0,'I',1],{1:'s',0:A}),cB))
    fadd(out,fc.graph([(0,),(0,1),(0,),(0,2),(2,)],[0,1,1,2,0,2],{0:'s',1:B,2:A}))
    fadd(out,fscale(fc.graph([(0,),(0,),(0,2),(2,)],[0,'I',2,0,2],{0:'s',2:A}),cB))
    return out
t=time.time(); fc=Face2(d,M1,M2); tot=defaultdict(lambda:defaultdict(int))
for sw in (0,1): fadd(tot,run(fc,sw))
L=Lap(d,M1,M2); L.build(5,4); print('built %.0fs'%(time.time()-t),flush=True)
for k in sorted(tot):
    r=L.red({q:v for q,v in tot[k].items() if v}); print(k,'reduced nonzero terms:',len(r))
