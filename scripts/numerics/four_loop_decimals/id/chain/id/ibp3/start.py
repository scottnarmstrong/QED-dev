"""Start values as power series in e."""
from system import *
from flint import fmpq_series as Q,arb_series as A,arb,ctx
ctx.cap=18
if __name__=='__main__':
    for L in [1,2,3]:
        X=Q([0,1])
        for k in ([0] if L<3 else [0,2,7]):
            ts,p,Z=series(L,5,X,{j:int(j==k)*X**4 for j in [0,2,7]},report=k==0)
            print('L',L,'unit',k,p)
            for n,t in enumerate(ts):
                print(n,t.valuation(),list(t)[:p+8])
