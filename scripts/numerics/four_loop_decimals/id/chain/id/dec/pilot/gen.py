"""Sectors, relations and reduction certificates of the words (all.json); arguments: words or ALL, output file."""
import sys,json,os
assert os.path.isabs(sys.argv[2]) and '/id/dec/' in sys.argv[2]
WORDS=None if sys.argv[1]=='ALL' else [tuple(map(int,w)) for w in sys.argv[1].split(',')]; OUT=sys.argv[2]
src_=open('@W@/id/dec/perword.py').read(); i=src_.index("tot={}; good=[]")
exec(src_[:i])
OPS={}
def full(v,extra=None):
    """exact multipliers of the original rows"""
    v=dict(v); v[(-1,())]=unit*-1; hist=[]
    while True:
        k=max((i for i in v if i in rows),key=key,default=None)
        if k is None: break
        v=step(v,k,rows[k],hist)
    q=-v.pop((-1,())); w={}; undo(hist,unit,q,w); W={}
    for j in reversed(order):
        if j not in w: continue
        a,b=w.pop(j);hh,g=H[j];u,u2=undo(hh,a,b*g,w);bump(W,rid[j],u,u2)
    den=unit
    for u,b in W.values(): den=den*(b//den.gcd(b))
    for a in v.values(): f=q//q.gcd(a); den=den*(f//den.gcd(f))
    return den,{n:u*(den//b) for n,(u,b) in W.items()},{i:a*(den//q) if den//q*q==den else (a*den)//q for i,a in v.items()}
pj=lambda p:[[int(a),int(b),int(c)] for (a,b),c in p.to_dict().items()]
def origin(ref):
    k,D,U,j=ref; a=M.sec[k]; n=0
    for v in basisrem(a.t,D):
        for u in basisrem(len(a.aux),U):
            e=tuple(i+1 for i in v)+tuple(-i for i in u)
            if D+U:
                for z,T in enumerate(a.aut[1:],1):
                    r,h=M.change(k,e,T); r=r.copy(); add(r,(k,e),-one*h)
                    if r:
                        if n==j: return ['sym',k,list(e),z],h,r
                        n+=1
            for z,(r,h) in enumerate(list(M.ibp(k,e))[:M.L*(M.L+1)]):
                if r:
                    if n==j: return ['ibp',k,list(e),z],h,r
                    n+=1
from family import basisrem
WL=[]; tot_=[]
for WORD in (WORDS or list(words(3))):
    E=route(WORD); A_,(TT_,*_)=canon(E,3); aa=M.sec[M.ids[A_]]; vec=[matvec(v,TT_) for m,v in E]; e=[0]*aa.N
    for (m,v),u in zip(E,vec): e[A_.index((m,signed(u)))]+=1
    raw_=[]; poly={}
    for c,P in tr(WORD):
        r={tuple(e):c*2**(3-len(P))}
        for i,j in P: r=mul(r,aa.dot(vec[i-10],vec[j-10]))
        acc(poly,r); raw_.append([pj(c*one if not isinstance(c,int) else one*c),[[i-10,j-10] for i,j in P]])
    WL.append(dict(word=WORD,sector=aa.k,powers=e,vec=[list(map(int,v)) for v in vec],trace=raw_)); tot_.append((aa.k,poly))
nm_=[M.norm(k,p) for k,p in tot_]; h=max(x[1] for x in nm_); r={}
for x,hh in nm_: acc(r,x,h//hh)
certs=[]; used=set(); todo=[]
def cert_(name,v,h):
    den,W,v2=full(v); certs.append(dict(name=name,h=h,q=pj(den),target=[[k,list(x),pj(y)] for (k,x),y in v.items()],mult=[[n,pj(y)] for n,y in W.items()],mast=[[k,list(x),pj(y)] for (k,x),y in v2.items()]))
    used.update(W); return [i for i in v2]
seen=set(); todo=cert_('word',r,h)
while todo:
    i=todo.pop()
    if i in seen: continue
    seen.add(i); p,hh=M.de(i); print('master',desc(i),flush=True)
    todo+=cert_(['de',i[0],list(i[1])],p,hh)
rel=[]
for n in sorted(used):
    tag,h_,r_=origin(cert[n][1]); assert r_==src[n],n; rel.append([n,tag,h_])
secs=set(); 
def polyc(x): return pj(x) if not isinstance(x,int) else [[0,0,x]]
routes=[]
SEC={k:M.sec[k] for k in range(len(M.sec))}
from functools import lru_cache
RT={}
def note(k,inds,T,tid):
    ret=M.rep(k,inds,T); kk=(k,tuple(inds),tid)
    if kk in RT: return
    if ret is None: RT[kk]=None; return
    b,dest,repl=ret; a=M.sec[k]; m=[]
    for h_ in range(9):
        if h_ in dest: m.append([1,[[dest[h_],[[0,0,1]]]]])
        else: m.append([2 if h_>=a.t else 1,[[i,polyc(x)] for i,x in repl[h_]]])
    RT[kk]=[b.k,m]
oc=M.change
def ch(k,e,T=None):
    a=M.sec[k]; inds=mask(e[:a.t]); tid=0 if T is None else a.aut.index(T)
    if not(T is None and len(inds)==a.t): note(k,inds,T,tid)
    return oc.__wrapped__(M,k,e,T) if hasattr(oc,'__wrapped__') else Model.change.__wrapped__(M,k,e,T)
M.change=ch
for n,tag,_ in rel:
    k,e_=tag[1],tuple(tag[2])
    if tag[0]=='ibp': list(M.ibp(k,e_))
    else: M.change(k,e_,M.sec[k].aut[tag[3]])
for k,p in tot_: M.norm(k,p)
for i in seen: M.de(i)
ks={k for k,_,_ in RT}|{v[0] for v in RT.values() if v}|{t[1] for _,t,_ in rel}|{i[0] for i in seen}|{k for k,_ in tot_}
S=[dict(k=k,lines=[[m,list(v)] for m,v in SEC[k].A],aux=[list(x) for x in SEC[k].aux],moves=[[i,j,[[h_,[[a_,polyc(c_)] for a_,c_ in l]] for h_,l in sh]] for i,j,sh in SEC[k].moves]) for k in sorted(ks)]
json.dump(dict(words=WL,sectors=S,routes=[[k,list(i),t,v] for (k,i,t),v in sorted(RT.items())],relations=rel,certs=certs),open(OUT,'w'))
print('sectors',len(S),'routes',len(RT),'of them zero',sum(v is None for v in RT.values()),'relations',len(rel),'ibp',sum(t[0]=='ibp' for _,t,_ in rel),'certificates',len(certs))
