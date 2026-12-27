"""Chooses a basis of the lattice of labels modulo a prime (lat2)."""
import store
import numpy as np
src=open('@W@/id/dec/exact.py').read(); exec(src[:src.index("SPLIT_SOLVE=1")])
from math import comb
p=2305843009213693951; s0=int(sys.argv[1]) if len(sys.argv)>1 else 123456789123; N=26
Pq=[pow(s0,j,p) for j in range(200)]
def lau(num,den):
    def pol(Q):
        c0={}
        for (a,b),c in Q.to_dict().items(): c0[int(a)]=(c0.get(int(a),0)+int(c)*Pq[int(b)])%p
        A_=max(c0,default=0); o=[0]*(A_+1)
        for a,c in c0.items():
            for k in range(a+1): o[k]=(o[k]+c*comb(a,k)*pow(4,a-k,p))%p
        v=next((i for i,x in enumerate(o) if x),None)
        return v,(o[v:]+[0]*N)[:N] if v is not None else None
    a,x=pol(num)
    if a is None: return None
    b,y=pol(den); iv=pow(y[0],-1,p); z=[]
    for i in range(N): z.append((x[i]-sum(z[j]*y[i-j] for j in range(i)))*iv%p)
    return a-b,z
ordm={'6d33':2,'25':1,'29d5':1,**{x:0 for x in ('25d5','25d3','32d5','35','35d6','43','43d7')}}
ms=sorted({k for k in DE if k[0]==3}|set(W[0]),key=lambda j:str(j)); ms=[m for m in ms if m not in sub]; pos={m:i for i,m in enumerate(ms)}; n=len(ms); print('masters',n)
om=[ordm.get(dn(m[1:]),3) for m in ms]; SH=10; W_=22
def vec(v,k,div=True):
    o=[[0]*W_ for _ in range(n)]
    for m,x in v.items():
        q_=lau(x.n,x.m)
        if not q_: continue
        a,z=q_; a+=k-om[pos[m]]+SH; assert a>=0,(a,)
        for i,c in enumerate(z):
            if a+i<W_: o[pos[m]][a+i]=c
    return o
val=lambda z:next((i for i,c in enumerate(z) if c),99)
class Lat:
    def __init__(s_): s_.b=[]
    def red(s_,u):
        for j,a,inv,v,_ in s_.b:
            b=u[j]; vb=val(b)
            if vb<a or vb>=99: continue
            b=b[a:]; q_=[sum(inv[l]*b[i-l] for l in range(i+1))%p for i in range(W_-a)]
            for g in range(n):
                vg=v[g]
                if any(vg): u[g]=[(x-sum(q_[l]*vg[i-l] for l in range(min(i,W_-a-1)+1)))%p for i,x in enumerate(u[g])]
        return u
CUT=W_-6
def build(gens):
    X=[(nm,[r[:] for r in v]) for nm,v in gens]; B_=[]
    while X:
        best=min((val(v[j]),i,j) for i,(nm,v) in enumerate(X) for j in range(n))
        if best[0]>=CUT: break
        a,i,j=best; nm,v=X.pop(i); c=v[j][a:]+[0]*a; iv=pow(c[0],-1,p); inv=[]
        for q in range(W_): inv.append(((1 if q==0 else 0)-sum(inv[l]*c[q-l] for l in range(q)))*iv%p)
        B_.append((j,a,inv,v,nm)); L_=Lat(); L_.b=[B_[-1]]; X=[(m_,L_.red(u)) for m_,u in X]
    return B_
def inside(B_,u):
    L_=Lat(); L_.b=B_; u=L_.red([r[:] for r in u]); return min(val(r) for r in u)>=CUT
RA=store.load(open(B+'redall.json','r')); used=set(store.load(open(B+'exact36.json','r'))['labels']); 
G=[(('master',dn(m[1:])),vec({m:u1},om[pos[m]])) for m in ms]
B0=build(G); 
CVl=[(i,0,rh) for i,rh in store.load(open(B+'cand.json','r'))+store.load(open(B+'cand2.json','r'))[:0]]
Wv=[vec({m:x*pw(T,3).inv() for m,x in v.items()},0) for v in W]
print('W0 in the lattice of the masters alone:',inside(B0,Wv[0]),'least valuation of W0',min(val(r) for r in Wv[0])-SH,flush=True)
cnt=0; t1=time.time(); hist=[]; ORIG=list(G)
for i,k,rh in CVl+sorted(RA,key=lambda x:(len(x[0][1]) and sum(1 for a in x[0][1] if a>0),sum(abs(a) for a in x[0][1]))):
    r,h=load(rh); h=h if not isinstance(h,int) else one*h
    v={}
    for j,y in r.items():
        key=(3,)+j; key=sub.get(key,key); v[key]=v.get(key,z0)+F(y,h)
    u=vec(v,k)
    if inside(B0,u): continue
    ORIG.append(((dn(i)+''.join('u%d'%j*(-x) for j,x in enumerate(i[1]) if x<0),k,i),[r_[:] for r_ in u]))
    B0=build([(b[4],b[3]) for b in B0]+[((dn(i)+''.join('u%d'%j*(-x) for j,x in enumerate(i[1]) if x<0),k,i),u)]); cnt+=1
    q=inside(B0,Wv[0]); hist.append(q)
    print(cnt,'added',dn(i),i[1],'order',k,'volume',sum(b[1]-SH for b in B0),'W0 inside',q,'W1',inside(B0,Wv[1]),'%.0fs'%(time.time()-t1),flush=True)
    if time.time()-t1>450: print('time limit'); break
v0=sum(b[1]-SH for b in B0); B0=build(ORIG); assert len(B0)==36 and sum(b[1]-SH for b in B0)==v0; print('one pass: volume',v0)
store.dump([b[4] for b in B0],open(B+'lat2.json','w')); print('basis',[b[4] if b[4][0]=='master' else b[4][:2] for b in B0])
