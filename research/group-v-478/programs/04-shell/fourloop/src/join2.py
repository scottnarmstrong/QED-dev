"""join2.py A.bin B.bin OUT.bin NT : A plus the candidate rows (numbers above NT, below 900000000) of B; if B has targets they must be equal"""
import sys; from array import array
sys.argv_=sys.argv
def raw(fn):
    a=array('q'); f=open(fn,'rb').read(); a.frombytes(f); nm,nt,w=a[:3]; p=3; ms=[(a[p+2*i],a[p+2*i+1]) for i in range(nm)]; p+=2*nm; rows=[]
    for _ in range(nt): i,n=a[p],a[p+1]; s=p; p+=2+n*(3+w); rows.append((i,n,a[s+2:p]))
    return ms,w,rows
ms,w,A=raw(sys.argv[1]); mr,w2,B=raw(sys.argv[2]); nt=int(sys.argv[4]); ix={m:i for i,m in enumerate(ms)}
for m in mr:
    if m not in ix: ix[m]=len(ms); ms.append(m)
def val(M,n,d): return {M[d[t*(3+w)]]:tuple(d[t*(3+w)+1:(t+1)*(3+w)]) for t in range(n)}
TA={i:val(ms,n,d) for i,n,d in A if i<=nt}; TB={i:val(mr,n,d) for i,n,d in B if i<=nt}; assert not TB or all({k:v[0] for k,v in TA[i].items()}=={k:v[0] for k,v in TB[i].items()} for i in TA),'targets differ'
used={r[0] for r in A}; k=0
for i,n,d in B:
    if i<=nt or i>900000000 or i in used: continue
    d=array('q',d)
    for t in range(n): d[t*(3+w)]=ix[mr[d[t*(3+w)]]]
    A.append((i,n,d)); k+=1
o=array('q',[len(ms),len(A),w])
for m in ms: o.extend(m)
for i,n,d in A: o.extend((i,n)); o.extend(d)
open(sys.argv[3],'wb').write(o.tobytes()); print('added',k,'rows',len(A))
