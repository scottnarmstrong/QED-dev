"""Integer weights of the seven panels. Writes weights8.json."""
from amp import *
MS=[mats(a,b,S) for a,b in BR]; n=len(MS)
def ex(p,w): M,l=MS[p]; return max((m[:16,:16]@w/w).max() for m in M)*l/math.log(2)
lg=lambda x:math.log2(x.max())
W=[np.maximum(opt(M)[1],2.0**-9) for M,l in MS]; EX=[ex(p,w) for p,w in enumerate(W)]
def local(p,w):   # the terms which depend on the weights of panel p
    return ex(p,w)+(lg(1/w) if p==0 else lg(W[p-1]/w))+(lg(w) if p==n-1 else lg(w/W[p+1]))
tot=lambda:sum(ex(p,w) for p,w in enumerate(W))+lg(1/W[0])+sum(lg(W[p]/W[p+1]) for p in range(n-1))+lg(W[-1])
print('start %.2f'%tot())
rng=np.random.default_rng(1)
for sweep in range(60):
    st=0.5*0.93**sweep; a=tot()
    for p in range(n):
        cur=local(p,W[p])
        for _ in range(250):
            u=W[p]*np.exp(st*rng.normal(size=16)*(rng.random(16)<0.25)); z=local(p,u)
            if z<cur: cur=z; W[p]=u
    if sweep%10==9: print(sweep,'%.2f'%tot(),flush=True)
out=[]; prev=None; fac=0.0
for p in range(n):
    w=W[p]/W[p].min()*8; w=np.array([max(1,round(z)) for z in w],float); e=ex(p,w)
    rho=1/w.min() if p==0 else (out[-1]['f']/w).max()
    M,l=MS[p]; L=e*math.log(2)/l
    I=[max(1.0,1.0005*max((m[16+k,:16]@w).max() for m in M)/L) for k in range(40)]
    if p: I=[max(z,o/rho) for z,o in zip(I,out[-1]['I'])]
    I=[float(math.ceil(z)) for z in I]
    if p: rho=max(rho,max(o/z for z,o in zip(I,out[-1]['I'])))
    fac+=math.log2(rho)+e; out.append(dict(f=w,I=I,ex=e)); print(BR[p],'2^%.2f'%e,'passage 2^%.2f'%math.log2(rho),[int(z) for z in w],[int(z) for z in I])
print('total factor to weight 1 at 5/3: 2^%.2f, to the largest function 2^%.2f, to the largest integral 2^%.2f'%(fac,fac+lg(out[-1]['f']),fac+math.log2(max(out[-1]['I']))))
import json; json.dump(dict(S=S,w=[[int(z) for z in list(o['f'])+o['I']] for o in out],ex=[o['ex'] for o in out]),open(f'weights{S}.json','w'))
