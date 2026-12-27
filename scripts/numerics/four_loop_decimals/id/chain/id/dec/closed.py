"""Closes the system: further combinations and their derivatives."""
import sys,os,store,json,time; sys.dont_write_bytecode=True
A_='@W@/id/ibp3'; os.chdir(A_); sys.path.insert(0,A_)
src=open('@W@/id/dec/exact.py').read(); exec(src[:src.index("DE={}")]); CX=one.context(); t0=time.time()
D=store.load(open(B+'exactF.json','r')); nm=D['names']; n=36
mk=lambda x:F(CX.from_dict(x[0]),CX.from_dict(x[1])); AA=[{j:mk(x) for j,x in v.items()} for v in D['A']]; w=[{j:mk(x) for j,x in v.items()} for v in D['w']]
t=d-4
def order(x):
    o=0
    if not x.n: return 99
    for P,sg in ((x.n,1),(x.m,-1)):
        while True:
            y=P//t
            if y*t!=P: break
            P=y;o+=sg
    return o
def at4(P): return sum((c_*(one*4)**a*s**b for (a,b),c_ in P.to_dict().items()),one*0)
def lead(x,k):
    if order(x)>k: return z0
    assert order(x)==k; a,b=x.n,x.m
    while a//t*t==a: a=a//t
    while b//t*t==b: b=b//t
    return F(at4(a),at4(b))
tF=F(t); sub_=lambda a,b:a+-b
def split(v,ks):
    o=[]; v=dict(v)
    for k in ks:
        l={j:lead(x,k) for j,x in v.items()}; l={j:x for j,x in l.items() if x.n}; o.append(l)
        fac=u1
        for _ in range(abs(k)): fac=fac*(tF if k>0 else tF.inv())
        v=lin((u1,v),(-fac,l))
    return o
dv=lambda v: lin((u1,{i:x.ds() for i,x in v.items()}),*[(x,AA[i]) for i,x in v.items()])
IN=['21d4d5','35d5','39d4','6d1d2d3','7d1d2d3','9d2d4','9d2d3d4','10d2d4','10d2d3d4','12d2d3d4','15d3d4','16d3d4','19d3d4','10d2d44','16d3d44','16d33d4','t^3*0','t^1*25','25d5','25d3','t^1*29d5','32d5']
ix={x:i for i,x in enumerate(nm)}; q=lambda a,b=1:F(one*a,one*b)
co=[{'41':q(1),'43':q(1)},{'36d6':q(1),'20d4d5':q(1),'36d3':q(1),'36d2':q(1)},{'37d3':q(1),'20d4d5':q(1),'37':-(F(1+s,s))},{'34d6':q(1),'36d2':q(-1)},{'35d6':q(1),'20d4d5':F(one*4,s+4),'36d2':q(-1),'43':q(-1,2),'43d7':-F(s,one*2)}]
pv=['41','36d6','37d3','34d6','35d6']; co=[{ix[a]:x for a,x in c.items()} for c in co]
cm,c0=split(w[0],(-1,0)); print('W = c/t + ..: c has',len(cm),'entries; on the 14 labels outside:',{nm[j]:str(x.n)+' / '+str(x.m) for j,x in cm.items() if nm[j] not in IN})
al=[cm.get(ix[x],z0) for x in pv]; rest=lin((u1,cm),*[(-a,c) for a,c in zip(al,co)]); print('c in the span of the 22 and the 5:',all(nm[j] in IN for j in rest))
use=[k for k in range(5) if al[k].n]; drop=int(sys.argv[1]) if len(sys.argv)>1 else use[-1]; print('combinations in c',[pv[k] for k in use],'eliminated:',pv[drop])
fs=[('W',w[0])]+[(x,{ix[x]:u1}) for x in IN]+[('K_'+pv[k],co[k]) for k in range(5) if k!=drop]; N=len(fs)
Bm=[];lam=[];Rmin=99
for nm_,v in fs:
    dvv=dv(v); row={}; r=dvv
    if nm_=='W': 
        l=split(dvv,(-1,))[0]; j=next(iter(cm)); mu=l[j]*cm[j].inv(); row[0]=mu; r=lin((u1,r),(-mu,w[0]))
    e=split(r,(0,))[0]; e=dict(e)
    la=e.get(ix[pv[drop]],z0)*al[drop].inv(); la_=la
    if la.n: r=lin((u1,r),(-(la*tF),w[0])); e=lin((u1,e),(-la,cm))
    lam.append(la)
    for a,(x,g) in enumerate(fs[1:],1):
        if x[:2]=='K_': y=e.get(ix[x[2:]],z0)
        else: continue
        if y.n: row[a]=y; r=lin((u1,r),(-y,g)); e=lin((u1,e),(-y,g))
    for a,(x,g) in enumerate(fs[1:],1):
        if x[:2]!='K_':
            y=e.get(ix[x],z0)
            if y.n: row[a]=y; r=lin((u1,r),(-y,g)); e=lin((u1,e),(-y,g))
    assert not e,(nm_,[nm[j] for j in e]); o=min([order(x) for x in r.values()]+[99]); assert o>=1,(nm_,o); Rmin=min(Rmin,o); Bm.append(row)
print('closed: %d functions, R in O(t^%d) exactly in Q(d,s), %.0fs'%(N,Rmin,time.time()-t0))
sz=lambda x:(max(a.degrees()[1] for a in (x.n,x.m) if a),max(abs(int(c)).bit_length() for P in (x.n,x.m) for c in P.to_dict().values()))
print('A(s) at d=4: entries',sum(map(len,Bm)),'max degree in s',max(sz(x)[0] for r in Bm for x in r.values()),'bits',max(sz(x)[1] for r in Bm for x in r.values()),'| lam entries',sum(1 for x in lam if x.n),'max',max(sz(x) for x in lam if x.n))
fac={}
for r in Bm:
    for x in r.values():
        for f_,e_ in x.m.factor()[1]: fac[str(f_)]=max(fac.get(str(f_),0),e_)
print('denominators',fac); print('row W:',{fs[a][0]:'(%s)/(%s)'%(x.n,x.m) for a,x in list(Bm[0].items())[:4]})
for i in range(1,N):
    if len(Bm[i])<=3: print(fs[i][0],"' =",{fs[a][0]:'(%s)/(%s)'%(x.n,x.m) for a,x in Bm[i].items()})
R_=[{i}|set(Bm[i]) for i in range(N)]
for _ in range(6): R_=[set().union(*[R_[j] for j in r]) for r in R_]
bl=[];seen=set()
for i in range(N):
    if i not in seen: b=[j for j in R_[i] if i in R_[j]]; seen|=set(b); bl.append([fs[j][0] for j in b])
print('blocks',[b for b in bl if len(b)>1],'reached from W',len(R_[0]))
store.dump(dict(f=[x for x,_ in fs],C=[{nm[j]:(x.n.to_dict(),x.m.to_dict()) for j,x in v.items()} for _,v in fs],A=[{a:(x.n.to_dict(),x.m.to_dict()) for a,x in r.items()} for r in Bm],lam=[(x.n.to_dict(),x.m.to_dict()) for x in lam]),open(B+'closed_basis.json','w'))
