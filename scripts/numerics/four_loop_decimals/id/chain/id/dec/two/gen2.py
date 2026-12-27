"""Certificates of the sums of the two-loop words (two.json); arguments: two search depths."""
import sys,os,json,time; sys.dont_write_bytecode=True
A_='@W@/id/ibp3'; os.chdir(A_); sys.path.insert(0,A_)
from reduce import *
B='@W@/id/dec/'; t0=time.time(); sys.setrecursionlimit(100000)
TO={2:0,4:1,6:2,0:4,1:5,3:6,5:7}; C_LINES=[[0,[1,0,0]],[1,[0,1,-1]],[1,[0,1,0]],[1,[1,-1,1]]]; C_AUX=[(0,1)]
M=Model(2); V=Model(2,True); LCM=lambda a,b:a//a.gcd(b)*b
W1=json.load(open(B+'word1/words1.json')); WORDS=['00113','00131','00311','01013','01031','01103','01130','01301','01310','03011','03101','03110']
EW=[json.load(open(B+'word1/E_%s.json'%w)) for w in WORDS]; EN=json.load(open(B+'word1/E_none.json'))
def pol(p,rest): return sum((x[-1]*d**x[0]*(one if rest else s**x[1]) for x in p),one*0)
def bring(Mo,sec,entries,rest):
    """{label: poly} and the common denominator (integer, power of d)"""
    L=[(m,tuple(v)) for m,v in sec['lines']]; b,T=canon(tuple(L),2); T=T[0]; S=Mo.sec[Mo.ids[b]]; to=[b.index((m,signed(matvec(v,T)))) for m,v in L]; assert len(set(to))==len(L)
    rows=[S.dot(T[a],T[c]) for a,c in sec['dots']]; mx=max(sum(x[2]) for x in entries); po={}; dd=any(x[4]!=[[0,1]] for x in entries)
    for _,pw,nu,num,de in entries:
        e=[0]*S.N
        for i,n in zip(to,pw): e[i]=n
        assert de in ([[0,1]],[[1,2]]); assert not dd or de==[[1,2]]
        q={tuple(e):one}
        for r,n in zip(rows,nu):
            for _ in range(n): q=mul(q,r)
        acc(po,q,pol(num,rest)*2**(mx-sum(nu)))
    r,h=Mo.norm(S.k,po); return r,one*h*2**mx*(2*d if dd else 1)
def total(parts):
    H=one
    for _,h in parts: H=LCM(H,h)
    o={}
    for r,h in parts: acc(o,r,H//h)
    return o,H
def content(vs):
    g=one*0
    for x in vs:
        g=g.gcd(x) if g else x
        if g==1: break
    return g
class Elim:
    """rows of a Solver with exact multipliers of the original relations: full[i] = (R, L, Q), Q*R = sum L_n row_n"""
    def __init__(z,Mo): z.M=Mo; z.Z=Solver(Mo); z.full={}; z.orig=[]
    def reduce(z,v,lam,q,deps):
        for i in deps:
            if i not in v: continue
            R,L,Q=z.full[i]; a,b=v[i],R[i]; g=a.gcd(b); a,b=a//g,b//g; g2=a.gcd(Q); a2,Q2=a//g2,Q//g2; f=b*Q2
            v={j:x*f for j,x in v.items()}; q=q*f; lam={j:x*f for j,x in lam.items()}
            for j,x in R.items(): add(v,j,-x*(a*Q2))
            for j,x in L.items(): add(lam,j,x*a2)
            g=content(list(v.values())+list(lam.values())+([q] if q else []))
            if g!=1 and g: v={j:x//g for j,x in v.items()}; lam={j:x//g for j,x in lam.items()}; q=q//g
        return v,lam,q
    def row(z,i):
        if i in z.full: return
        r,deps=z.Z.src[i]
        for j in deps: z.row(j)
        n=len(z.orig); z.orig.append((z.Z.ref[id(r)],r)); v,lam,_=z.reduce({j:one*x for j,x in r.items()},{n:-one},one*0,deps)
        g=content(v.values()); z.full[i]=({j:x//g for j,x in v.items()},{j:-x for j,x in lam.items()},g); assert max(v,key=z.Z.key)==i
    def cert(z,v0):
        v={i:one*x for i,x in v0.items()}; lam={}; q=one
        while True:
            i=max((i for i in v if i in z.Z.src),key=z.Z.key,default=None)
            if i is None: break
            z.row(i); v,lam,q=z.reduce(v,lam,q,[i])
        return v,lam,q
    def search(z,targets,depth):
        for tot in range(depth+1):
            for k in sorted(z.M.sec):
                a=z.M.sec[k]; na=len(a.aux)-(2 if z.M.vac else 0)
                for D in range(tot+1):
                    if tot-D==0 or na: z.Z.gen(k,D,tot-D)
            print('  depth',tot,'rows',z.Z.count,'open',[sorted(map(desc,z.Z.rest(r))) for r in targets],'%.1fs'%(time.time()-t0),flush=True)
pj=lambda p:[[int(a),int(b),int(c)] for (a,b),c in (one*p).to_dict().items()]
Hs=total([bring(M,E['sector_s'],E['Hs'],False) for E in EW]); T_s=[(['words','s'],)+Hs]
for a,b in ((1,2),(2,2)): T_s.append((['bubble',a,b],{(3,(a,b,1,0,0)):one},one))
T_r=[]
for nm in ('H0','H1'):
    x=total([bring(V,E['sector_rest'],E[nm],True) for E in EW]); print(nm,'sum over the words: labels',len(x[0])); T_r.append((['words',nm],)+x)
T_r.append((['tadpole',3],{(0,(1,3,0,0,0)):one},one))
out=[]; certs=[]; rel=[]; RT={}; BASE=0
def origin(Mo,ref):
    k,D,U,j=ref; a=Mo.sec[k]; n=0; na=len(a.aux)-(2 if Mo.vac else 0)
    for v in basisrem(a.t,D):
        for u in basisrem(na,U):
            e=tuple(i+1 for i in v)+tuple(-i for i in u)+(0,)*(len(a.aux)-na)
            if D+U:
                for z,T in enumerate(a.aut[1:],1):
                    r,h=Mo.change(k,e,T); r=r.copy(); add(r,(k,e),-one*h)
                    if r:
                        if n==j: return ['sym',k,list(e),z],h,r
                        n+=1
            for z,(r,h) in enumerate(list(Mo.ibp(k,e))[:6]):
                if r:
                    if n==j: return ['ibp',k,list(e),z],h,r
                    n+=1
polyc=lambda x: pj(x) if not isinstance(x,int) else [[0,0,x]]
def hook(Mo,RT):
    def note(k,inds,T,tid):
        kk=(k,tuple(inds),tid)
        if kk in RT: return
        ret=Mo.rep(k,inds,T)
        if ret is None: RT[kk]=None; return
        b,dest,repl=ret; a=Mo.sec[k]; RT[kk]=[b.k,[[1,[[dest[h],[[0,0,1]]]]] if h in dest else [2 if h>=a.t else 1,[[i,polyc(x)] for i,x in repl[h]]] for h in range(a.N)]]
    def ch(k,e,T=None):
        a=Mo.sec[k]; inds=mask(e[:a.t]); tid=0 if T is None else a.aut.index(T)
        if not(T is None and len(inds)==a.t): note(k,inds,T,tid)
        return Model.change.__wrapped__(Mo,k,e,T)
    Mo.change=ch
RTs,RTr={},{}; doc=[]
for Mo,T,dep,RT_,side in ((M,T_s,int(sys.argv[1]),RTs,'s'),(V,T_r,int(sys.argv[2]),RTr,'rest')):
    E=Elim(Mo); print(side,[(t[0],len(t[1])) for t in T],'highest powers',max(sum(e[:Mo.sec[k].t])-Mo.sec[k].t for t in T for k,e in t[1]),max(-sum(e[Mo.sec[k].t:]) for t in T for k,e in t[1])); E.search([t[1] for t in T],dep); loc=[]
    for nm,r,h in T: loc.append((nm,r,h)+E.cert(r)); print('  ',nm,'relations',len(loc[-1][4]),'->',[desc(i) for i in loc[-1][3]],'%.1fs'%(time.time()-t0),flush=True)
    used=sorted({n for c in loc for n in c[4]}); num={n:len(rel)+i for i,n in enumerate(used)}; hook(Mo,RT_)
    for n in used:
        ref,r0=E.orig[n]; tag,h_,r_=origin(Mo,ref); assert r_==r0; rel.append([num[n],[tag[0],TO[tag[1]],tag[2],tag[3]] if tag[0]=='sym' else [tag[0],TO[tag[1]],tag[2],([[0,0],[0,1],[1,0],[1,1]] if side=='rest' else [[0,0],[0,1],[0,2],[1,0],[1,1],[1,2]])[tag[3]]],h_])
        if tag[0]=='ibp': list(Mo.ibp(tag[1],tuple(tag[2])))
        else: Mo.change(tag[1],tuple(tag[2]),Mo.sec[tag[1]].aut[tag[3]])
    for nm,r,h,v,lam,q in loc: certs.append(dict(name=nm,at=side,h=pj(h),q=pj(q),target=[[TO[k],list(e),pj(x)] for (k,e),x in r.items()],mult=[[num[n],pj(x)] for n,x in sorted(lam.items())],mast=[[TO[k],list(e),pj(x)] for (k,e),x in v.items()]))
    for S in (Mo.sec.values() if side=='s' else ()):
        for r in range(1,S.t):
            for I in it.combinations(range(S.t),r): Mo.change(S.k,tuple(int(i in I) for i in range(S.N)))
    for Es,key in ((EW,'sector_s'),) if side=='s' else ((EW,'sector_rest'),):
        for X in Es:
            for nm in (('Hs',) if side=='s' else ('H0','H1')): bring(Mo,X[key],X[nm],side=='rest')
RT={**{k:v for k,v in RTr.items()},**RTs}; assert all(RTs[k]==v for k,v in RTr.items() if k in RTs)
S_=[]
for k in sorted(M.sec and range(len(M.S)),key=lambda k:TO[k]):
    S=M.sec[k]; S_.append(dict(k=TO[k],lines=[[m,list(v)] for m,v in S.A],aux=[list(x) for x in S.aux],moves=[[i,j,[[h,[[a,polyc(c)] for a,c in l]] for h,l in sh]] for i,j,sh in S.moves]))
b,Ts=canon(tuple((m,tuple(v)) for m,v in C_LINES),2); T=Ts[0]; S=M.sec[M.ids[b]]; assert S.k==4
imgC=[[1,[[b.index((m,signed(matvec(v,T)))),[[0,0,1]]]]] for m,v in C_LINES]+[[2,[[i,polyc(x)] for i,x in enumerate(S.dot(T[u],T[v])) if x]] for u,v in C_AUX]
S_.insert(3,dict(k=3,lines=C_LINES,aux=[list(x) for x in C_AUX],moves=[]))
routes=[[TO[k],list(i),t,v and [TO[v[0]],v[1]]] for (k,i,t),v in RT.items()]
def compose(I):
    if len(I)==4: return [1,imgC]
    J=tuple(sorted(imgC[h][1][0][0] for h in I)); v=RT[4,J,0]
    if v is None: return None
    out=[]
    for den,l in imgC:
        D=1; po={}
        for i,_ in l:
            if i<5: D=max(D,v[1][i][0])
        for i,c in l:
            c=pol(c,False)
            if i==5: add(po,5,c*D); continue
            for j,x in v[1][i][1]: add(po,j,c*pol(x,False)*(D//v[1][i][0]))
        n=den*D
        while n%2==0 and all(int(c)%2==0 for x in po.values() for c in x.to_dict().values()): n//=2; po={j:x//2 for j,x in po.items()}
        out.append([n,[[j,pj(x)] for j,x in sorted(po.items())]])
    return [v[0],out]
for r in range(1,5):
    for I in it.combinations(range(4),r):
        v=compose(I); routes.append([3,list(I),0,v if r==4 or v is None else [TO[v[0]],v[1]]])
json.dump(dict(about="two loops; format of pilot/all.json with 5 variables; sectors as in RelTwo.prob; ibp tag = [ibp,sector,exponents,[i,j]]; cert: q*target = +-(sum mult*relation) + mast; target/h = value: words s/H0/H1 = sum over the twelve words of word1/ of Hs/H0/H1; 'at' = s or rest",sectors=S_,routes=sorted(routes,key=lambda x:(x[0],x[2],x[1])),relations=rel,certs=certs),open(B+'two/two.json','w'),separators=(',',':'))
for c in certs:
    m=[x for _,p in c['mult'] for x in p]; print(c['name'],'labels',len(c['target']),'relations',len(c['mult']),'degree d',max([x[0] for x in m]+[0]),'s',max([x[1] for x in m]+[0]),'bits',max([abs(x[2]).bit_length() for x in m]+[0]),'->',[(x[0],x[1]) for x in c['mast']])
print('relations',len(rel),'routes',len(routes),'zero',sum(r[3] is None for r in routes),'bytes',os.path.getsize(B+'two/two.json'))
