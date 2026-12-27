"""Change of unknowns which makes the system regular."""
from sysA import *
def gauge(a):
    v={k:ordp(y,S+a) for k,(x,y) in A.items()}; m=[0]*n
    for it in range(n+2):
        ch=False
        for (i,j),w in v.items():
            if w-m[i]+m[j]>1: m[i]=w+m[j]-1; ch=True
        if not ch: return m
    return None
if __name__=='__main__':
    for a in (0,1,2,4,16): print(a,gauge(a))
