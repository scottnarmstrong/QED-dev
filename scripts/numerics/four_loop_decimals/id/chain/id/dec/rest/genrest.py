"""Certificates of the points at rest (restall.json); arguments: output file, words or ALL, MASTERS."""
import store
import sys; ARG=sys.argv[1:]; sys.argv=['x']
exec(open('@W@/id/dec/rest/lab.py').read().split("if __name__")[0])
import flint as fl,time
assert ARG[0].startswith(B+'rest/'); t0=time.time(); X_=fl.fmpz_poly([0,1])
Z=Solver(V)
def seed(k,D,U):
    Z.gen(k,D,U)
targets=[]; words_=[]
for w in ARG[1:]:
    if w=='MASTERS':
        from vac import atzero
        M3=Model(3); ex=json.load(open(B+'closed.json')); sm={(m['label'][0],tuple(m['label'][1])) for m in ex['masters']}
        de=store.load(open('de3a.json','r'))[1]; sm|=set(de)
        for i in sorted(sm):
            targets.append((['label',i[0],list(i[1])],{atzero(M3,i):one},one))
        continue
    for x in (WS if w=='ALL' else [w]):
        S,(R0,R1),nw=restlabels(x); words_.append(x)
        for nm,R in (('h0',R0),('h1',R1)):
            if R: r,h=norm_(S,R); targets.append(([nm,x],r,h))
need={i for _,r,_ in targets for i in r}; print('targets',len(targets),'labels',len(need),flush=True)
mx=defaultdict(int); mu=defaultdict(int)
for k,e in need: t=V.sec[k].t; mx[k]=max(mx[k],sum(e[:t])-t); mu[k]=max(mu[k],-sum(e[t:]))
top=max(mx.values()); U_=max(mu.values())
for tot in range(0,top+U_+1):
    for k in sorted(V.sec):
        a=V.sec[k]; na=len(a.aux)-3
        for D in range(tot+1):
            U=tot-D
            if U<=(U_ if na else 0) and D<=top+1 and (D+a.t<=top+5): Z.gen(k,D,U)
    if tot>=2:
        rs=set().union(*[set(Z.rest(r)) for _,r,_ in targets]); print('depth',tot,'rows',Z.count,'open',len(rs),[desc(i) for i in sorted(rs,key=Z.key)][:8],'%.0fs'%(time.time()-t0),flush=True)
        if len(rs)<=3 and all(desc(i) in ('0','2','7') for i in rs): break
up=lambda x: x if isinstance(x,fl.fmpz_poly) else fl.fmpz_poly([int(x)]) if isinstance(x,int) else (lambda D:fl.fmpz_poly([D.get(i,0) for i in range(max(D,default=0)+1)]))({a:int(c) for (a,b),c in x.to_dict().items() if b==0 or 1/0})
class Row:
    pass
full={}; rid={}
def content(v):
    g=fl.fmpz_poly([0])
    for x in v: g=g.gcd(x)
    return g
def reduce_(v,lam,q,deps):
    """v, lam dicts of fmpz_poly: q*(target) - sum lam rows = v"""
    for i in deps:
        if i not in v: continue
        R,L,Q=full[i]; a,b=v[i],R[i]; g=a.gcd(b); a,b=a//g,b//g
        g2=a.gcd(Q); a2,Q2=a//g2,Q//g2
        v={j:x*b*Q2 for j,x in v.items()}; q=q*b*Q2; lam={j:x*b*Q2 for j,x in lam.items()}
        for j,x in R.items():
            y=v.get(j,0*q)-x*a*Q2
            if y: v[j]=y
            else: v.pop(j,None)
        for j,x in L.items():
            y=lam.get(j,0*q)+x*a2
            if y: lam[j]=y
            else: lam.pop(j,None)
        g=content(list(v.values())+list(lam.values())+[q])
        if g!=1: v={j:x//g for j,x in v.items()}; lam={j:x//g for j,x in lam.items()}; q=q//g
    return v,lam,q
sys.setrecursionlimit(100000); orig=[]
def getrow(i):
    if i in full: return
    r,deps=Z.src[i]
    for j in deps: getrow(j)
    n=len(orig); orig.append((Z.ref[id(r)],r)); v,lam,q=reduce_({j:up(x) for j,x in r.items()},{n:fl.fmpz_poly([-1])},fl.fmpz_poly([0]),deps)
    g=content(v.values()); full[i]=({j:x//g for j,x in v.items()},{j:-x for j,x in lam.items()},g); assert max(v,key=Z.key)==i
certs=[]; pj=lambda p:[[a,0,int(c)] for a,c in enumerate(up(p).coeffs()) if c]
for nm,r,h in targets:
    v={i:up(x) for i,x in r.items()}; lam={}; q=fl.fmpz_poly([1])
    while True:
        i=max((i for i in v if i in Z.src),key=Z.key,default=None)
        if i is None: break
        getrow(i); v,lam,q=reduce_(v,lam,q,[i])
    certs.append(dict(name=nm,h=pj(h),q=pj(q),target=[[k,list(e),pj(x)] for (k,e),x in r.items()],mult=[[n,pj(x)] for n,x in lam.items()],mast=[[k,list(e),pj(x)] for (k,e),x in v.items()]))
print('exact %.0fs'%(time.time()-t0),'rows eliminated',len(orig),flush=True)
used=sorted({n for c in certs for n,_ in c['mult']})
def origin(ref):
    k,D,U,j=ref; a=V.sec[k]; n=0; na=len(a.aux)-3
    for v in basisrem(a.t,D):
        for u in basisrem(na,U):
            e=tuple(i+1 for i in v)+tuple(-i for i in u)+(0,)*(len(a.aux)-na)
            if D+U:
                for z,T in enumerate(a.aut[1:],1):
                    r,h=V.change(k,e,T); r=r.copy(); add(r,(k,e),-one*h)
                    if r:
                        if n==j: return ['sym',k,list(e),z],h,r
                        n+=1
            for z,(r,h) in enumerate(list(V.ibp(k,e))[:12]):
                if r:
                    if n==j: return ['ibp',k,list(e),z],h,r
                    n+=1
mv=[(i,j) for i,j,_ in V.S[0].moves if i<3 and j<3]
rel=[]
for n in used:
    tag,h_,r_=origin(orig[n][0]); assert r_==orig[n][1]; 
    if tag[0]=='ibp': tag[3]=list(mv[tag[3]])
    rel.append([n,tag,h_])
RT={}; polyc=lambda x: [[int(a),int(b),int(c)] for (a,b),c in x.to_dict().items()] if not isinstance(x,int) else [[0,0,x]]
def note(k,inds,T,tid):
    ret=V.rep(k,inds,T); kk=(k,tuple(inds),tid)
    if kk in RT: return
    if ret is None: RT[kk]=None; return
    b,dest,repl=ret; a=V.sec[k]; RT[kk]=[b.k,[[1,[[dest[h],[[0,0,1]]]]] if h in dest else [2 if h>=a.t else 1,[[i,polyc(x)] for i,x in repl[h]]] for h in range(9)]]
def ch(k,e,T=None):
    a=V.sec[k]; inds=mask(e[:a.t]); tid=0 if T is None else a.aut.index(T)
    if not(T is None and len(inds)==a.t): note(k,inds,T,tid)
    return Model.change.__wrapped__(V,k,e,T)
V.change=ch
for n,tag,_ in rel:
    if tag[0]=='ibp': list(V.ibp(tag[1],tuple(tag[2])))
    else: V.change(tag[1],tuple(tag[2]),V.sec[tag[1]].aut[tag[3]])
for x in words_:
    S,(R0,R1),_=restlabels(x)
    for R in (R0,R1):
        if R: norm_(S,R)
ks={k for k,_,_ in RT}|{v[0] for v in RT.values() if v}|{t[1] for _,t,_ in rel}|{x[0] for c in certs for x in c['target']+c['mast']}
S_=[dict(k=k,lines=[[m,list(v)] for m,v in V.sec[k].A],aux=[list(x) for x in V.sec[k].aux],moves=[[i,j,[[h,[[a,polyc(c)] for a,c in l]] for h,l in sh]] for i,j,sh in V.sec[k].moves if i<3 and j<3]) for k in sorted(ks)]
json.dump(dict(about='points at rest, 3 loops, s = 0; format of pilot/all.json; ibp tag = [ibp,sector,exponents,[i,j]]; cert: q*target = sum mult*row + mast up to one sign; target/h = value',words=words_,sectors=S_,routes=[[k,list(i),t,v] for (k,i,t),v in sorted(RT.items())],relations=rel,certs=certs),open(ARG[0],'w'),separators=(',',':'))
for c in certs[:100]:
    m=[x for _,p in c['mult'] for x in p]; print(c['name'],'labels',len(c['target']),'relations',len(c['mult']),'degree',max([x[0] for x in m]+[0]),'bits',max([abs(x[2]).bit_length() for x in m]+[0]),'->',[desc((x[0],tuple(x[1]))) for x in c['mast']])
print('relations',len(rel),'ibp',sum(t[0]=='ibp' for _,t,_ in rel),'sectors',len(S_),'routes',len(RT),'zero',sum(v is None for v in RT.values()),'bytes',os.path.getsize(ARG[0]))
