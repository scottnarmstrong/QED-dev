"""prodl.py OUT LO HI EXTRA NPROC FIRSTID [SECTORS]: simple convergent labels of the canonical sectors for the layers below 11 lines, each convergent by itself (power counting):
 kind 0: scalar, C: u.v, Q: (u.v)^2 ; u,v loop parts of the line momenta of the host (all 11 lines, not only those of the sector).
 dots from 0 up to EXTRA above the first value where a label of any kind exists."""
import sys
from cand2 import *
def work4(a):
    f,m,extra=a; H=HS[f]; S=Sec2(H,m); L=H.L; N=H.N; idx=S.mi; vs=[]
    for l in range(H.n0):
        v=tuple(H.lines[l][0]); s=next(x for x in v if x); v=tuple(int(x/s) for x in v)
        if v not in vs: vs.append(v)
    def dotp(a,b):
        r={}
        for i in range(L):
            for j in range(L):
                c=a[i]*b[j]
                if c: k=H.ix[min(i,j),max(i,j)]; r[k]=r.get(k,0)+c
        return {k:c for k,c in r.items() if c}
    def mul(x,y):
        r={}
        for a,c in x.items():
            for b,d in y.items(): t=idx[min(a,b),max(a,b)]; r[t]=r.get(t,0)+c*d
        return {k:Fr(c) for k,c in r.items() if c}
    one={N:1}; W=[('0','1',mul(one,one))]
    for i in range(len(vs)):
        for j in range(i,len(vs)):
            q=dotp(vs[i],vs[j]); n=''.join('%+d'%c if c else '0' for c in vs[i])+'.'+''.join('%+d'%c if c else '0' for c in vs[j])
            if q: W+=[('C',n,mul(q,one)),('Q',n,mul(q,q))]
            if i!=j:
                a2=mul(dotp(vs[i],vs[i]),dotp(vs[j],vs[j])); b2=mul(q,q) if q else {}; w={k:a2.get(k,0)-b2.get(k,0) for k in set(a2)|set(b2)}; W.append(('B','G('+n+')',{k:c for k,c in w.items() if c}))
    # degree of each numerator in each region, once per sector: hard regions the highest, soft regions the lowest degree with a coefficient that does not vanish
    def nz(q,w): return any(sum(x*w.get(k,0) for k,x in r.items()) for r in q)
    hd=[[max(d for d,q in by.items() if nz(q,w)) for _,_,w in W] for out,n,by in S.fl]; sd=[[min(d for d,q in by.items() if nz(q,w)) for _,_,w in W] for ph,el,n,by in S.so]
    base=[0]*N; res=[]; first=None
    for l in S.S.on: base[l]=1
    for k in range(0,14-len(S.S.on)):
        if first is not None and k>first+extra: break
        for c in cwr(S.S.el,k):
            nu=list(base)
            for l in c: nu[l]+=1
            nu=tuple(nu); up=[2*(sum(nu[a] for a in out)-n)-1 for out,n,by in S.fl]; dn=[1-(n-2*sum(nu[a] for a in ph)-sum(nu[a] for a in el)) for ph,el,n,by in S.so]
            for w,(kind,name,W0) in enumerate(W):
                if all(h[w]<=u for h,u in zip(hd,up)) and all(z[w]>=d for z,d in zip(sd,dn)):
                    if first is None: first=k
                    res.append((k,kind,nu,name,S.labels(nu,W0)))
    return a,first,res
if __name__=='__main__':
    import multiprocessing as mp; from collections import Counter
    out,lo,hi,extra,nproc,tid=sys.argv[1],*map(int,sys.argv[2:7]); HS,rec,(NF,L,N,n0)=readmap('w/hosts.map')
    reps=sorted({(c,d) for a,b,c,d,X in rec},key=lambda x:(-bin(x[1]).count('1'),x)); only=set(tuple(map(int,l.split())) for l in open(sys.argv[7])) if len(sys.argv)>7 else None
    todo=[(f,m,extra) for f,m in reps if lo<=bin(m).count('1')<=hi and (only is None or (f,m) in only)]; st=Counter(); nk=Counter()
    with mp.get_context('fork').Pool(nproc) as p, open(out,'w') as o, open(out+'.ix','w') as fi:
        for (f,m,_),first,res in p.imap(work4,todo):
            t=bin(m).count('1'); kinds=set(r[1] for r in res if r[0]==first) if res else set(); nk[t,''.join(sorted(kinds)) or 'none']+=1
            for k,kind,nu,name,lab in res:
                st[t,kind]+=1
                for e,c in lab.items(): print(tid,f,*e,1,0,0,c,file=o)
                print(tid,t,f,m,kind,k-first,','.join(map(str,nu)),name,file=fi); tid+=1
    print('labels by (lines, kind)',sorted(st.items())); print('kinds at the smallest number of dots, sectors',sorted(nk.items()))
