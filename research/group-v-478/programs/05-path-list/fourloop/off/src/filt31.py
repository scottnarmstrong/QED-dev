"""filt31.py IN.b31 OUT.b31 LO HI: value file without the targets LO <= number < HI and without the relations between usual integrals (above 900000000)"""
import sys,numpy as np
a=np.fromfile(sys.argv[1],dtype=np.int64); lo,hi=int(sys.argv[3]),int(sys.argv[4]); nm,nt,w=map(int,a[:3]); p=3+2*nm; keep=[]
for _ in range(nt):
    n=int(a[p+1]); e=p+2+n*(3+w)
    if a[p]<900000000 and not lo<=a[p]<hi: keep.append(a[p:e])
    p=e
assert p==len(a); h=a[:3+2*nm].copy(); h[1]=len(keep); np.concatenate([h]+keep).tofile(sys.argv[2]); print('targets',nt,'kept',len(keep))
