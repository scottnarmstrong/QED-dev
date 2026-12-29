"""joinblk.py OUT.bin BLOCK0.bin BLOCK1.bin .. : join values that were calculated in blocks of functions (same targets, disjoint functions). Relations (numbers above 900000000) are left out: take them from a separate run (merge.py). The column of the other labels must be equal in all blocks."""
import sys; from array import array
def raw(fn):
    a=array('q'); a.frombytes(open(fn,'rb').read()); nm,nt,w=a[:3]; p=3; ms=[(a[p+2*i],a[p+2*i+1]) for i in range(nm)]; p+=2*nm; rows={}
    for _ in range(nt):
        i,n=a[p],a[p+1]; s=p+2; p=s+n*(3+w)
        if i<=900000000: assert i not in rows; rows[i]=(n,a[s:p])
    assert p==len(a); return ms,w,rows
ms=[];ix={};tot={};W=None;c0={}
for b,fn in enumerate(sys.argv[2:]):
    m,w,R=raw(fn); assert W in (None,w); W=w; mp=[]
    for x in m:
        if x[0]<0: assert x==m[0]
        else: assert x not in ix,('function in two blocks',x)
        if x not in ix: ix[x]=len(ms); ms.append(x)
        mp.append(ix[x])
    if b: assert set(R)==set(tot)
    for i,(n,d) in R.items():
        o=tot.setdefault(i,[0,array('q')]); z=None
        for t in range(n):
            e=d[t*(3+w):(t+1)*(3+w)]
            if m[e[0]][0]<0:
                z=e.tobytes()
                if b: continue
            e[0]=mp[e[0]]; o[0]+=1; o[1].extend(e)
        if b==0: c0[i]=z
        else: assert c0[i]==z,('column of the other labels differs',i)
o=array('q',[len(ms),len(tot),W])
for m in ms: o.extend(m)
for i,(n,d) in tot.items(): o.extend((i,n)); o.extend(d)
open(sys.argv[1],'wb').write(o.tobytes()); print('functions',len(ms)-1,'rows',len(tot),'rows with other labels',sum(z is not None for z in c0.values()))
