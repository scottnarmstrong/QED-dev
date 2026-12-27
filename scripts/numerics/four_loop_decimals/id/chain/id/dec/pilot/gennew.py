"""Reduction of the new labels of the words (new.json)."""
import store
import sys,json,time,os
G_='@W@/id/dec/pilot/'; OUT=G_+'new.json'
src_=open(G_+'gen.py').read(); per=open(G_+'../perword.py').read()
exec(per[:per.index("M=Model(3); cert=")]); from fast import make
M=Model(3); Z=make(M); key=Z.key
for k in range(0,44):
    t=sum(b>0 for b in M.sec[k].b) if k in M.sec else 9
    for D in range(4):
        if k in (1,6,43,15) or t<=5: Z.gen(k,D,3-D)
    if t<=4: Z.gen(k,4,0)
old=set(store.load(open('de3a.json','r'))[1]); J=json.load(open(G_+'../masters_labels.json'))
new=[(m['label'][0],tuple(m['label'][1])) for m in J['masters']]; new=[i for i in new if i not in old]
print('old masters',len(old),'new labels to reduce',len(new),'rows',len(Z.src),'%.0fs'%(time.time()-t0),flush=True)
sys.setrecursionlimit(100000); order=[];rows_={};H={};rid={};src={};cert=[]
def get(i):
    if i in rows_: return rows_[i]
    r,deps=Z.src[i]
    for j in deps: get(j)
    v=dict(r); hist=[]
    for j in deps:
        if j in v: v=step(v,j,rows_[j],hist)
    g=gcds(v.values()); v={j:x//g for j,x in v.items()} if not g.is_one() else v
    assert max(v,key=key)==i
    n=len(cert); cert.append((i,Z.ref[id(r)])); src[n]=r; rows_[i]=v; H[i]=(hist,g); rid[i]=n; order.append(i); return v
class Lazy:
    def __contains__(z,i): return i in Z.src
    def __getitem__(z,i): return get(i)
rows=Lazy()
a=src_.index("def full("); b=src_.index("WL=[]"); exec(src_[a:b])
certs=[]; used=set()
for i in new:
    den,W,v2=full({i:one}); ok=set(v2)<=old
    certs.append(dict(name=['label',i[0],list(i[1])],h=1,q=pj(den),target=[[i[0],list(i[1]),[[0,0,1]]]],mult=[[n,pj(y)] for n,y in W.items()],mast=[[k,list(x),pj(y)] for (k,x),y in v2.items()])); used.update(W)
    m=[x for _,p in certs[-1]['mult'] for x in p]; print(desc(i),'relations',len(W),'old masters',len(v2),'all old:',ok,'degree d',max([x[0] for x in m]+[0]),'s',max([x[1] for x in m]+[0]),'bits',max([abs(x[2]).bit_length() for x in m]+[0]),'%.0fs'%(time.time()-t0),flush=True); assert ok
WL=[]; tot_=[]; seen=set(); a=src_.index("rel=[]\n"); rest_=src_[a:]; exec(rest_)
print('bytes',os.path.getsize(OUT),'entries',sum(len(src[n]) for n in used))
