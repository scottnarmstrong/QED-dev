"""Labels of all relations of the three-loop reduction (labels)."""
import sys,os,json,store,time; sys.dont_write_bytecode=True
A='@W@/id/ibp3'; os.chdir(A); sys.path.insert(0,A)
from certificate import *
unit=one; t0=time.time()
def gcds(v):
    g=None
    for u in v:
        g=u if g is None else g.gcd(u)
        if g.is_one():return unit
    return (g if g.leading_coefficient()>0 else -g) if g else unit
def step(v,k,r,hist):
    b,c=r[k],v.pop(k); g=b.gcd(c); b,c=b//g,c//g
    if not b.is_one(): v={i:x*b for i,x in v.items()}
    for i,x in r.items():
        if i!=k: add(v,i,-x*c)
    g=gcds(v.values()) if v else unit
    if not g.is_one(): v={i:x//g for i,x in v.items()}
    hist.append((k,b,c,g)); return v
def bump(w,i,u,v):
    if not u:return
    if i in w:
        a,b=w[i];m=b.gcd(v);u=a*(v//m)+u*(b//m);v=(v//m)*b
        if not u:del w[i];return
    g=u.gcd(v);w[i]=(u//g,v//g)
def undo(hist,u,v,w):
    for i,b,c,g in reversed(hist):
        v=v*g;bump(w,i,-c*u,v);u=u*b;m=u.gcd(v);u,v=u//m,v//m
    return u,v
M=Model(3); cert=json.load(open('polarization3.json')); T,h=tracevec(M)
de=load(store.load(open('de3a.json','r'))[0]); masters=[k for k in store.load(open('de3a.json','r'))[1]]
seeds=defaultdict(dict)
for n,(_,ref,_) in enumerate(cert): seeds[tuple(ref[:3])].setdefault(ref[3],[]).append(n)
src={}
for tag,Z in seeds.items():
    for j,r in enumerate(M.eqs(*tag)):
        for n in Z.get(j,[]): src[n]=r
order=[];rows={};H={};rid={}
for n,((k,e),ref,deps) in enumerate(cert):
    i=(k,tuple(e)); v=dict(src[n]); hist=[]
    for a in deps:
        if order[a] in v: v=step(v,order[a],rows[order[a]],hist)
    g=gcds(v.values()); v={j:x//g for j,x in v.items()} if not g.is_one() else v
    rows[i]=v;H[i]=(hist,g);rid[i]=n;order.append(i)
pos={i:n for n,i in enumerate(order)}
print('relations',len(rows),'entries',sum(map(len,src.values())),'%.0fs'%(time.time()-t0),flush=True)
key=Solver(M).key
x4=(d,s)
def low(p,N): return {(int(a),int(b)):int(c) for (a,b),c in p.compose(x4[0]+4,x4[1]).to_dict().items() if a<N}
def ordr(p):
    k=0
    while True:
        a=p//(d-4)
        if a*(d-4)!=p: return k
        p=a;k+=1
tot={}
def one_(nm,v,Ns=(8,12,60)):
    v=dict(v); v[(-1,())]=unit*-1; hist=[]
    while True:
        k=max((i for i in v if i in rows),key=key,default=None)
        if k is None:break
        v=step(v,k,rows[k],hist)
    q=-v.pop((-1,())); w={}; undo(hist,unit,q,w); W={}
    for j in reversed(order):
        if j not in w:continue
        a,b=w.pop(j);hh,g=H[j];u,u2=undo(hh,a,b*g,w);bump(W,rid[j],u,u2)
    den=unit
    for u,b in W.values(): den=den*(b//den.gcd(b))
    for a in v.values(): f=q//q.gcd(a);den=den*(f//den.gcd(f))
    L=set()
    for n in W: L|=set(src[n])
    DUMP[nm]=dict(rel=sorted(W),r=ordr(den),lab=sorted(L),mast=[(i,ordr(q//q.gcd(x))) for i,x in v.items()],q=str(den.factor()))
    print(nm,len(W),'pole of the denominator',ordr(den),'labels',len(L),flush=True)
DUMP={}
one_('TARGET',T)
for i in masters:
    p,hh=M.de(i); one_(desc(i),p)
sec={k:dict(A=M.sec[k].A,aux=M.sec[k].aux,b=M.sec[k].b) for k in range(len(M.sec))}
store.dump(dict(D=DUMP,sec=sec,masters=masters),open('@W@/id/dec/poles/labels.json','w'))
