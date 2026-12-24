"""Ray margins of f3c, own code: alpha_i=c_i s^w_i, series mod p=2^61-1. Terms 1, P, Q (Q = P at the mirrored point).
Every term is multiplied by the inverse SQUARE of its own U at every d: the exact power U^(-d/2) is NOT used,
so at d != 4 this tests the coefficients only.
usage: [JOBS=8] rays.py pickle maxentry nsample terms(e.g. 1PQ) [seed]"""
import sys,os,random,itertools,pickle
from math import gcd
from multiprocessing import Pool
from flint import nmod_poly,nmod
p=2**61-1; TR=26
MOD=nmod_poly([0]*TR+[1],p); Z0=nmod_poly([0],p)
class L:
    __slots__=('o','f')
    def __init__(s,o,f): s.o=o;s.f=f
def norm(a):
    if a.f==0: return a
    n=0
    while a.f[n]==0:n+=1
    return L(a.o+n,a.f.right_shift(n)) if n else a
def mul(a,b): return L(a.o+b.o,(a.f*b.f)%MOD)
def add(a,b):
    if a.f==0:return b
    if b.f==0:return a
    o=min(a.o,b.o);return norm(L(o,(a.f.left_shift(a.o-o)+b.f.left_shift(b.o-o))%MOD))
def neg(a): return L(a.o,-a.f)
def inv(a):
    a=norm(a);g=nmod_poly([int(a.f[0]**-1)],p);n=1
    while n<TR:n*=2;g=(g*(2-a.f*g))%MOD
    return L(-a.o,g)
def prod(*a):
    r=a[0]
    for b in a[1:]:r=mul(r,b)
    return r
def S(*a):
    r=a[0]
    for b in a[1:]:r=add(r,b)
    return r
def expm(f):
    r=nmod_poly([1],p);t=r;n=1
    while True:
        t=(t*(-f))%MOD
        if t==0:return r
        t=t*int(nmod(n,p)**-1);r+=t;n+=1
def tree(D,n):
    if n==0:return D[()]
    g={}
    for k,c in D.items():g.setdefault(k[0],{})[k[1:]]=c
    return [(e,tree(g[e],n-1)) for e in sorted(g,reverse=True)]
def horner(t,vals,i=0):
    if i==len(vals):return L(0,nmod_poly([t],p))
    r=None
    for e,sub in t:
        c=horner(sub,vals,i+1)
        if r is None:r=c
        else:
            for _ in range(prev-e):r=mul(r,vals[i])
            r=add(r,c)
        prev=e
    for _ in range(prev):r=mul(r,vals[i])
    return r
def blockP(a):
    V=S(a[1],a[4],a[5],a[6]);iV=inv(V);x1,x4,x5,x6=[mul(a[i],iV) for i in(1,4,5,6)]
    q=add(x5,x6);r=add(x4,x5);X=add(q,x4);c2=add(a[2],prod(V,x4,q));c7=add(a[7],prod(V,x1,q));W=add(c2,c7);iW=inv(W)
    y=mul(c7,iW);y1=mul(c2,iW);PhiP=add(prod(V,X,X),prod(W,y,y))
    h=add(mul(x4,x6),neg(mul(x1,x5)));g=prod(V,h,iW)
    al=add(mul(V,S(mul(x5,x6),prod(x4,x6,y1),prod(x1,x5,y))),neg(prod(V,V,h,h,iW)))
    be=mul(V,S(mul(x1,x4),prod(x1,x5,y1),prod(x4,x6,y)))
    return V,W,iV,iW,X,r,q,y,g,PhiP,al,be
def term(a,full):
    V,W,iV,iW,X,r,q,y,g,PhiP,al,be=blockP(a)
    b0=add(a[0],al) if full else a[0];b3=add(a[3],be) if full else a[3];T=add(b0,b3);iT=inv(T);z=mul(b3,iT)
    iU=prod(iV,iW,iT)
    return add(PhiP,prod(T,z,z)),mul(iU,iU),[iV,iW,iT,X,r,q,y,g,z],full
MIR=(2,1,0,7,6,5,4,3);NU=(1,1,1,2,2,2,2,2)
def margins(w,cs):
    a=[L(wi,nmod_poly([c],p)) for wi,c in zip(w,cs)]; m=[a[i] for i in MIR]
    ts=[]
    if '1' in WHICH:ts.append((1,term(a,True)))
    if 'P' in WHICH:ts.append((-1,term(a,False)))
    if 'Q' in WHICH:ts.append((-1,term(m,False)))
    os=sorted({t[1][0].o for t in ts});res=[]
    vals=[]
    for sg,(Phi,pre,v,full) in ts:
        val=mul(horner(TREE if full else TREE6,v),pre);vals.append((sg,Phi,val))
    # scaling w->w-sh multiplies val by s^(..): redo with shifted w when needed
    return os,vals
def job(w):
    out=[]
    a0,_=margins_orders(w)
    for sh in (a0 if len(set(w))>1 else [0]):
        ww=[x-sh for x in w];os,vals=margins(ww,CS);gr={}
        for sg,Phi,val in vals:
            if Phi.o<0:continue
            f=Phi.f.left_shift(Phi.o)%MOD if Phi.o<TR else Z0
            c0=int(f[0]);v=mul(val,L(0,expm(f-c0)));v=v if sg>0 else neg(v)
            gr[c0]=add(gr.get(c0,L(0,Z0)),v)
        o=min([norm(g).o for g in gr.values() if g.f!=0] or [99])
        out.append((sum(n*x for n,x in zip(NU,ww))+o,tuple(ww)))
    return min(out)
def margins_orders(w):
    a=[L(wi,nmod_poly([c],p)) for wi,c in zip(w,CS)];m=[a[i] for i in MIR]
    o=set()
    for f,c in((a,'1'),(a,'P'),(m,'Q')):
        if c in WHICH:o.add(term(f,c=='1')[0].o)
    return sorted(o),0
def init(pk,wh,seed):
    global TREE,TREE6,WHICH,CS;WHICH=wh
    P=pickle.load(open(pk,'rb'));D={};D6={}
    for k,c in P.items():
        c=c%p if isinstance(c,int) else c[0]*pow(c[1],-1,p)%p
        if c:
            D[k[1:10]]=c
            if k[1]+k[2]==6:D6[k[1:10]]=c
    TREE=tree(D,9);TREE6=tree(D6,9);random.seed(seed);CS=[random.randrange(1,p) for _ in range(8)]
if __name__=='__main__':
    pk,B,n,wh=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
    seed=int(sys.argv[5]) if len(sys.argv)>5 else 7
    random.seed(1);Wt=set()
    sets=[(0,1)]+[tuple(range(B+1))]
    for w in itertools.product((0,1),repeat=8):
        if 0<sum(w):Wt.add(w)
    while len(Wt)<n:
        w=[random.randint(0,B) for _ in range(8)];k=min(w);w=[x-k for x in w]
        if max(w)==0:continue
        k=gcd(*w);Wt.add(tuple(x//k for x in w))
    W=sorted(Wt)
    with Pool(int(os.environ.get('JOBS','8')),init,(pk,wh,seed)) as P_: r=P_.map(job,W,chunksize=4)
    m=min(r);print(pk,wh,'entries<=',B,'vectors',len(r),'min margin',m[0],'count',sum(q[0]==m[0] for q in r),'nonpositive',[q for q in r if q[0]<=0][:6],'at min',[q[1] for q in r if q[0]==m[0]][:4],flush=True)
