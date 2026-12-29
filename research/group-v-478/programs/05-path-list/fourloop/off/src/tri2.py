"""tri.py RES q OUT [mode]: complete basis with few lines first: labels ordered by lines; within a level the 283 of w/pref.d.ix, then functions of set 3 (s3_B1.ix), then the others (scalar and u.v that converge on the shell, few dots). Reports which of the 283 fall out.
Per level: rank of the labels against the number of usual integrals (minus relations) with at most so many lines"""
import sys,numpy as np,collections,os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
a=np.fromfile(sys.argv[1],dtype=np.int64); q=int(sys.argv[2]); n,m=int(a[0]),int(a[1]); a=a[2+m:].reshape(n,m+1); pos={int(x):i for i,x in enumerate(a[:,0])}; C=a[:,1:].astype(np.float64)
key=lambda t:(t[2],t[3],t[4],t[6],t[7]); rd=lambda f:[l.split() for l in open(f)]; S3={key(t) for t in rd('w/s3_B1.ix')}; pre=rd('w/pref.d.ix'); P={key(t) for t in pre}
oth=[t for f in ('w/c0.d.ix','w/c2.d.ix') for t in rd(f) if key(t) not in P]; cost={'0':0,'C':1,'Q':2}
L=[(int(t[1]),0,i,t) for i,t in enumerate(pre)]+[(int(t[1]),1 if key(t) in S3 else 2,(0 if t[8]=='1' else 1)+cost[t[4]]*2+4*int(t[5]),int(t[0]),t) for t in oth]; BAD=set(open('w/bad.ids').read().split()); L=[(x[0],0 if x[-1][0]=='109398' else 3 if x[-1][0] in BAD else x[1])+x[2:] for x in L if int(x[-1][0]) in pos and x[-1][0]!='700211']; L.sort(key=lambda x:x[:-1])
R=np.zeros((0,m)); piv=[]; keep=[]; fall=[]
def red(X):
    if len(piv): f=X[:,piv].copy(); X=np.mod(X-np.mod(f@R,q),q)
    return X
B=400
for s in range(0,len(L),B):
    blk=L[s:s+B]; X=red(C[[pos[int(x[-1][0])] for x in blk]].copy())
    for i,x in enumerate(blk):
        nz=np.nonzero(X[i])[0]
        if len(nz)==0:
            if x[1]==0: fall.append(x[-1])
            continue
        p=int(nz[0]); r=np.mod(X[i]*pow(int(X[i,p]),-1,q),q); 
        if i+1<len(blk): X[i+1:]=np.mod(X[i+1:]-np.outer(X[i+1:,p],r),q)
        if len(piv): R=np.mod(R-np.outer(R[:,p],r),q)
        R=np.vstack([R,r]); piv.append(p); keep.append(x)
    if len(piv)==m: 
        rest=[x[-1] for x in L[s+B:] if x[1]==0]; fall+=rest; break
c=collections.Counter(x[0] for x in keep); mi=collections.Counter()
for l in open('w/gen.allowed'): t=l.split(); mi[bin(int(t[0])&4095).count('1')]+=int(t[1])
print('basis',len(keep),'of',m,'; of the 283:',sum(x[1]==0 for x in keep),'; further functions of set 3:',sum(x[1]==1 for x in keep),'; others',sum(x[1]==2 for x in keep)); print('lines: functions / usual integrals',{k:(c[k],mi[k]) for k in sorted(mi)}); print('fall out',len(fall))
for t in fall: print('FALL',*t[:8])
open(sys.argv[3],'w').write('\n'.join(' '.join(x[-1]) for x in keep)+'\n')
