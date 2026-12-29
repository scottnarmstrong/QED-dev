"""combine.py IN.bin OUT.bin q K COMB LIST : new targets 1.. = the combinations LIST (numbers of lines in COMB, e.g. 1,3,5) of the target rows; candidates and relations are kept. Numbers are q-adic (order, digits, unit)."""
import sys; from array import array
fi,fo,q,K,cf,ls=sys.argv[1:7]; q=int(q); K=int(K); pw=[q**i for i in range(300)]; M=2**64-1
a=array('q'); a.frombytes(open(fi,'rb').read()); nm,nt,w=a[:3]; p=3+2*nm; head=a[3:p]; C=[]
for l in open(cf):
    t=[int(x) for x in l.split()]; assert len(t)==1+3*t[0]; C.append([tuple(t[1+3*i:4+3*i]) for i in range(t[0])])
want=[int(x) for x in ls.split(',')]; use=set(x[0] for k in want for x in C[k-1]); ntg=max(x[0] for c in C for x in c); T={}; rest=[]
for _ in range(nt):
    i,n=a[p],a[p+1]; s=p; p+=2+n*(3+w)
    if i in use:
        r={}
        for t in range(n):
            o=s+2+t*(3+w); r[a[o]]=(a[o+1],a[o+2],sum((a[o+3+k]&M)<<64*k for k in range(w)))
        T[i]=r
    elif i>ntg: rest.append((s,p))
assert set(T)==use
def scale(x,n,d):
    v,r,u=x; assert n%q and d%q; return (v,r,u*n*pow(d,-1,pw[r])%pw[r])
def add(x,y):
    if x is None: return y
    if x[0]>y[0]: x,y=y,x
    s=y[0]-x[0]; r=min(x[1],y[1]+s); u=(x[2]+y[2]*pw[s])%pw[r] if s<r else x[2]%pw[r]; v=x[0]
    if u==0: return ('zero',v+r)
    while u%q==0: u//=q; v+=1; r-=1
    return (v,r,u)
rows=[]; lost=999
for j,k in enumerate(want,1):
    S={}
    for i,n,d in C[k-1]:
        for m,x in T[i].items():
            y=scale(x,n,d); z=S.get(m)
            if z and z[0]=='zero': S[m]=y if y[0]+y[1]<=z[1] else (y[0],z[1]-y[0],y[2]%pw[z[1]-y[0]]) if z[1]>y[0] else z
            else: S[m]=add(z,y)
    r=array('q'); c=0
    for m in sorted(S):
        x=S[m]
        if x[0]=='zero': lost=min(lost,x[1]); continue
        c+=1; r.extend((m,x[0],x[1])); r.extend(((x[2]>>64*t&M)-(1<<64) if (x[2]>>64*t&M)>>63 else x[2]>>64*t&M) for t in range(w))
    rows.append((j,c,r))
o=array('q',[nm,len(rows)+len(rest),w]); o.extend(head)
for j,c,r in rows: o.extend((j,c)); o.extend(r)
for s,e in rest: o.extend(a[s:e])
open(fo,'wb').write(o.tobytes()); print('targets',[(j,k,c) for (j,c,_),k in zip(rows,want)],'other rows',len(rest),'vanishing sums known at least to order',lost)
