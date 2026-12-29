"""prodc.py OUT NPROC: numerators in the 11-line sectors that are single products, each convergent by itself:
 kind A: (u.v)(w.z)  u,v,w,z among the momenta of the lines (loop part) and p ; |u.v|<=|u||v| gives a positive scalar majorant
 kind B: Gram determinant G(u,v) = u^2 v^2-(u.v)^2, u,v line momenta or p
 kind C: degree 1, u.v
Euclid, p^2=-1 as in cand.py. Membership = linear conditions of power counting (cand2.Sec2)."""
import sys
from cand2 import *
def work3(f):
    H=HS[f]; m=2047; S=Sec2(H,m); nu=tuple([1]*11+[0]*3); S.space(nu); co=S.co; L=H.L; N=H.N; idx=S.mi
    vs=[]
    for a in range(11):
        v=tuple(H.lines[a][0]); s=next(x for x in v if x); v=tuple(int(x/s) for x in v)
        if (v,0) not in vs: vs.append((v,0))
    vs.append(((0,)*L,1))
    def dotp(a,b): # -> linear form in (invariants, 1)
        r={}
        for i in range(L):
            for j in range(L):
                c=a[0][i]*b[0][j]
                if c: k=H.ix[min(i,j),max(i,j)]; r[k]=r.get(k,0)+c
            c=a[0][i]*b[1]+a[1]*b[0][i]
            if c: k=H.ix[i,L]; r[k]=r.get(k,0)+c
        if a[1]*b[1]: r[N]=r.get(N,0)-a[1]*b[1]
        return {k:c for k,c in r.items() if c}
    def mul(x,y):
        r={}
        for a,c in x.items():
            for b,d in y.items(): t=idx[min(a,b),max(a,b)]; r[t]=r.get(t,0)+c*d
        return {k:Fr(c) for k,c in r.items() if c}
    ok=lambda w:w and all(sum(x*w.get(k,0) for k,x in r.items())==0 for r in co)
    n=len(vs); pr=[(i,j) for i in range(n) for j in range(i,n) if not (i==j==n-1)]; F={q:dotp(vs[q[0]],vs[q[1]]) for q in pr}; one={N:Fr(1)}; res=[]; seen=set()
    def put(kind,name,w):
        if not ok(w): return
        h=tuple(sorted(w.items()))
        if h in seen: return
        seen.add(h); res.append((kind,name,S.labels(nu,w)))
    nm=lambda q:'.'.join('p' if x==n-1 else ''.join('%+d'%c if c else '0' for c in vs[x][0]) for x in q)
    put('0','1',mul(one,one))
    for q in pr: put('C',nm(q),mul(F[q],one))
    for x in range(len(pr)):
        for y in range(x,len(pr)): put('A',nm(pr[x])+' * '+nm(pr[y]),mul(F[pr[x]],F[pr[y]]))
    for i in range(n):
        for j in range(i+1,n):
            a=mul(dotp(vs[i],vs[i]),dotp(vs[j],vs[j])); b=mul(F[i,j],F[i,j]); w={k:a.get(k,0)-b.get(k,0) for k in set(a)|set(b)}; put('B','G('+nm((i,j))+')',{k:c for k,c in w.items() if c})
    return f,n,len(S.mon),len(res),res
if __name__=='__main__':
    import multiprocessing as mp, cand2, cand
    HS,rec,(NF,L,N,n0)=readmap('w/hosts.map'); tid=200000; from collections import Counter
    with mp.get_context('fork').Pool(int(sys.argv[2])) as p, open(sys.argv[1],'w') as o, open(sys.argv[1]+'.ix','w') as fi:
        for f,n,mon,k,res in p.imap(work3,range(NF)):
            print('host',f,'momenta',n,'convergent products',dict(Counter(r[0] for r in res)))
            for kind,name,lab in res:
                for e,c in lab.items(): print(tid,f,*e,1,0,0,c,file=o)
                print(tid,11,f,2047,kind,name.replace(' ',''),file=fi); tid+=1
