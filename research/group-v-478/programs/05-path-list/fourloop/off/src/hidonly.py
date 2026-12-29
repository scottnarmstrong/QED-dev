"""hidonly.py IN.b31 OUT.b31 : only the relations between the usual integrals (numbers above 900000000) of a value file"""
import sys,numpy as np
a=np.fromfile(sys.argv[1],dtype=np.int64); nm,nt,w=map(int,a[:3]); p=3+2*nm; keep=[]
for _ in range(nt):
    n=int(a[p+1]); e=p+2+n*(3+w)
    if a[p]>900000000: keep.append(a[p:e])
    p=e
assert p==len(a); h=a[:3+2*nm].copy(); h[1]=len(keep); np.concatenate([h]+keep).tofile(sys.argv[2]); print('integrals',nm,'relations',len(keep),[len(k)//(3+w) for k in keep])
