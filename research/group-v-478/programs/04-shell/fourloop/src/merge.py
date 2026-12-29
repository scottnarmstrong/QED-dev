"""merge.py VALUES.bin REL.bin OUT.bin : VALUES without its own relations (numbers above 900000000) plus the relations of REL.bin (same q, K, c). Stops if a relation contains other labels (function with negative number)."""
import sys; from array import array
def raw(fn):
    a=array('q'); f=open(fn,'rb').read(); a.frombytes(f); nm,nt,w=a[:3]; p=3; ms=[(a[p+2*i],a[p+2*i+1]) for i in range(nm)]; p+=2*nm; rows=[]
    for _ in range(nt):
        i,n=a[p],a[p+1]; s=p; p+=2+n*(3+w); rows.append((i,n,a[s+2:p]))
    return ms,w,rows
ms,w,A=raw(sys.argv[1]); mr,w2,B=raw(sys.argv[2]); assert w==w2; ix={m:i for i,m in enumerate(ms)}
for m in mr:
    if m not in ix: ix[m]=len(ms); ms.append(m)
out=[r for r in A if r[0]<=900000000]; k=0
for i,n,d in B:
    if i<=900000000 or not n: continue
    d=array('q',d)
    for t in range(n):
        j=d[t*(3+w)]; assert mr[j][0]>=0,'relation with other labels'; d[t*(3+w)]=ix[mr[j]]
    k+=1; out.append((900000000+k,n,d))
o=array('q',[len(ms),len(out),w])
for m in ms: o.extend(m)
for i,n,d in out: o.extend((i,n)); o.extend(d)
open(sys.argv[3],'wb').write(o.tobytes()); print('relations',k,'functions',len(ms)-1,'rows',len(out))
