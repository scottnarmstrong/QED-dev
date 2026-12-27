"""Exact elimination for one word; helper functions of the reduction."""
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
tot={}; good=[]
PR=(1<<61)-1; PT=(1234567890123,987654321987)
def ev(p): return sum(int(c)*pow(PT[0],int(a),PR)*pow(PT[1],int(b),PR) for (a,b),c in p.to_dict().items())%PR
def one_(nm,v,Ns=(8,)):
    v0=dict(v); v=dict(v); v[(-1,())]=unit*-1; hist=[]
    while True:
        k=max((i for i in v if i in rows),key=key,default=None)
        if k is None:break
        v=step(v,k,rows[k],hist)
    q=-v.pop((-1,())); w={}; undo(hist,unit,q,w); W={}
    for j in reversed(order):
        if j not in w:continue
        a,b=w.pop(j);hh,g=H[j];u,u2=undo(hh,a,b*g,w);bump(W,rid[j],u,u2)
    tst=defaultdict(int)
    for n,(u,b) in W.items():
        z=ev(u)*pow(ev(b),-1,PR)%PR
        for i,x in src[n].items(): tst[i]=(tst[i]+z*ev(x))%PR
    iq=pow(ev(q),-1,PR); rhs=defaultdict(int)
    for i,x in v0.items(): rhs[i]=(rhs[i]+ev(x))%PR
    for i,x in v.items(): rhs[i]=(rhs[i]-ev(x)*iq)%PR
    ks=set(tst)|set(rhs); global good
    ok=any(all((tst[i]+sg*rhs[i])%PR==0 for i in ks) for sg in (1,-1)); good.append(ok)
    if not ok: print(nm,'IDENTITY FAILS')
    den=unit
    for u,b in W.values(): den=den*(b//den.gcd(b))
    for a in v.values(): f=q//q.gcd(a);den=den*(f//den.gcd(f))
    ent=sum(len(src[n]) for n in W); out=[]
    Y={n:u*(den//b) for n,(u,b) in W.items()}
    for N in Ns:
        D=0;bt=0;fac=0
        for n,y in Y.items():
            l=low(y,N)
            if l: D=max(D,max(m[1] for m in l));bt=max(bt,max(abs(c).bit_length() for c in l.values()))
            f=den.gcd(y);l=low(y//f,N)
            if l: fac+=(max(m[0] for m in l)+1)*(max(m[1] for m in l)+1)*(1+max(abs(c).bit_length() for c in l.values()))
        val=N*(D+2)*(bt+17)//8; out.append('N=%d deg s %d bits %d value %d B, entries x value %.1f MB, multipliers %.2f MB'%(N,D,bt,val,ent*val/1e6,fac/8e6))
    for n in W: tot[n]=1
    s_=tot.setdefault('sum',[0,0]); 
    print(nm,'relations',len(W),'entries',ent,'pole order of 1/q',ordr(den),'masters',len(v),'|',out[1] if len(out)>1 else out[0],'%.0fs'%(time.time()-t0),flush=True)
    if nm=='TARGET': print('   ',out,'\n    q =',den.factor(),flush=True)
    return len(W),ent

NAME={}
for w in words(3):
    E=route(w); A,(TT_,*_)=canon(E,3); a=M.sec[M.ids[A]]; vec=[matvec(v,TT_) for m,v in E]; e=[0]*a.N
    for (m,v),u in zip(E,vec): e[A.index((m,signed(u)))]+=1
    poly={}
    for c,P in tr(w):
        r={tuple(e):c*2**(3-len(P))}
        for i,j in P: r=mul(r,a.dot(vec[i-10],vec[j-10]))
        acc(poly,r)
    r,h=M.norm(a.k,poly); out={}; acc(out,r,8//h)
    print('WORD',''.join(map(str,w)),'sector',a.k,'different lines',len(A),'powers',e[:len(A)],end=' ')
    v0=dict(out); one_('W',out)
    red=dict(v0); hist=[]
    while True:
        k=max((i for i in red if i in rows),key=key,default=None)
        if k is None: break
        red=step(red,k,rows[k],hist)
    print('    masters',[desc(i).strip() for i in masters if i in red])
