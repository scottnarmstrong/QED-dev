#!/bin/bash
# step12.sh: second reference, last part: coordinates of all functions and derivatives in ../basis/path884.ix at M = 97/59, q = 65519 -> w/R.res, w/Aref2.npy
. "$(dirname "$(readlink -f "$0")")/env.sh"; Q=65519
off ./exch31 $Q 120 ../basis/path884.ix w/R.res $NT w/Rh6.b31 w/R.b31 > log/exchR.log 2>&1; cat log/exchR.log
$PY - <<'P'
import numpy as np
a=np.fromfile('w/R.res',dtype=np.int64); n,m=int(a[0]),int(a[1]); b=[int(x) for x in a[2:2+m]]; a=a[2+m:].reshape(n,m+1); r={int(x):i for i,x in enumerate(a[:,0])}
ix=[int(l.split()[0]) for l in open('../basis/path884.ix')]; c={x:i for i,x in enumerate(b)}; assert set(b)==set(ix),'basis changed'; pm=[c[x] for x in ix]
A=np.array([a[r[500000+i],1:][pm] for i in range(m)])%65519; np.save('w/Aref2.npy',A); F=np.array([a[r[x],1:][pm] for x in ix])%65519; print('functions are the unit matrix',(F==np.eye(m,dtype=np.int64)).all())
A1=np.load('w/Apath.npy'); d=(A!=0)!=(A1!=0); cl={int(l) for l in open('../basis/path884.closed')}; s=[i for i,x in enumerate(ix) if x in cl]; print('entries',int((A!=0).sum()),'first reference',int((A1!=0).sum()),'; places where only one is zero',int(d.sum()),'; closed system',int((A[s]!=0).sum()))
P
sha256sum w/Aref2.npy w/Apath.npy; say "step 12 done"
