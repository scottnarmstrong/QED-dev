"""Question 2: lattice of convergent labels at fixed z, over the local ring at h=0.
usage: q2.py L sysname z shell(0/1) maxnum"""
from lat import *
from hosts import *
from gen import hosts, seeds, Gen
import pickle,sys,time,random
def prepare(L,name,z,shell,maxnum,threads=6,ns=60,tag=None,extra=(),verbose=True,conv=None):
    H=hosts(L); d=pickle.load(open(D+'data/'+name+'.pkl','rb')); labs=d['labels']; ix={l:i for i,l in enumerate(labs)}
    tag=tag or name+('s' if shell else 'g')
    small=[]; cand=[]
    G=Gen(H)
    for i,(f,nu) in enumerate(labs):
        F=H.F[f]; k=G.key((f,nu))
        if k[2]<=1: small.append(i)
        num=k[3]
        if num<=maxnum and (conv or (lambda F,nu:F.conv(nu,shell)))(F,nu): cand.append(i)
    random.seed(5); hs=[random.randrange(P) for _ in range(ns)]
    # pass A: which candidates reduce to the true masters
    fn,err=run_solve(D+'data/'+name+'.sys',small,[(z,hs[0])],tag+'A',1); ms,_,res=read_out(fn)
    if verbose: print('masters from small labels',len(ms),err.strip().replace('\n','; '))
    fn,err=run_solve(D+'data/'+name+'.sys',cand+small,[(z,hs[0])],tag+'B',1); m2,_,res=read_out(fn); ms=set()
    for i in small: ms|=set(res[0][i])
    ms=sorted(ms); mset=set(ms)
    good=[i for i in cand if set(res[0][i])<=mset]
    if verbose: print('masters',len(ms),'convergent labels',len(cand),'reduced',len(good),err.strip().replace('\n','; '),flush=True)
    return H,labs,ix,ms,good,hs,G,tag
def laurent(name,req,ms,z,hs,tag,threads=6,K=8,basis=None):
    fn,err=run_solve(D+'data/'+name+'.sys',req,[(z,h) for h in hs],tag+'C',threads,'ser%d'%K,basis); f=open(fn); f.readline(); mpos={m:j for j,m in enumerate(ms)}
    ent=[];lo=0
    for l in f:
        x=l.split(); row={}
        for y in x[1:]:
            a,b=y.split(':'); b=b.split(','); v=int(b[0]); lo=min(lo,v); row[mpos[int(a)]]=(v,[int(t) for t in b[1:]])
        ent.append(row)
    return ent,lo,err.strip().split('\n')[-1]
def lattice(ent,lo,n,K=8):
    """basis of the lattice spanned by the rows; returns chosen rows, coordinates mod h^? of all rows (leading order)"""
    rows=[{j:[0]*(v-lo)+c for j,(v,c) in r.items()} for r in ent]  # absolute precision h^K
    N=K-lo; import copy
    work=[dict(r) for r in rows]; vals=[]
    def v(s): return next((i for i,x in enumerate(s) if x),N)
    ch=[]; active=set(range(len(rows))); cols=set(range(n)); index=0
    while cols:
        best=None
        for i in active:
            for j,s in work[i].items():
                if j in cols:
                    q=v(s)
                    if q<N and (best is None or q<best[0]): best=(q,i,j)
        if best is None: break
        q,i,j=best; index+=q+lo; ch.append(i); active.discard(i); cols.discard(j); pr=work[i]; inv=[]
        a=pr[j][q:]; iv=pow(a[0],-1,P)
        for n_ in range(N-q):
            x=1 if n_==0 else 0
            for t in range(1,n_+1): x-=a[t]*inv[n_-t]
            inv.append(x*iv%P)
        for k in list(active):
            s=work[k].get(j)
            if not s or v(s)>=N: work[k].pop(j,None); continue
            num=s[q:]; c=[sum(num[t]*inv[m-t] for t in range(m+1))%P for m in range(N-q)]
            for j2,s2 in pr.items():
                if j2 not in cols and j2!=j: continue
                t2=work[k].get(j2,[0]*N); new=list(t2)
                for a1,x in enumerate(c):
                    if x:
                        for b1,y in enumerate(s2):
                            if a1+b1>=N: break
                            if y: new[a1+b1]=(new[a1+b1]-x*y)%P
                work[k][j2]=new
            work[k].pop(j,None)
    return ch,index
def matinv_series(A,N):
    """inverse over F_p((h)) using flint: A n x n of (num,den) -> via evaluation is avoided; use nmod_series elimination"""
    raise NotImplementedError
