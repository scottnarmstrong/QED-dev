"""f3h sharp scan. hscan.py d CAP MODE i/n ; MODE=ctrl runs all controls on the rays where the bare margin is <=0. env SK (series window), INS, LIM"""
import os,sys,time
os.environ.setdefault('SK','30'); CHK=sys.argv[4]; MODE0=sys.argv[3]; sys.argv=['x',sys.argv[1],sys.argv[2],'oldC' if MODE0 in('ctrl','oldC') else MODE0]
from hs import *
import uv; from forest import *; import forest; from fractions import Fraction as Fr
fm=uv.Fam('h',DD); e=uv.els(fm); fo=[tuple(e[q] for q in t) if t!='1' else () for t in "1 A B AB C AC BC ABC D AD BD ABD E AE BE ABE DC ADC EC BEC".split()]
n=6; specs=[]
for a in 'KFS':
    for b in 'KFS':
        s=[('F',frozenset({0,3}|({1,4} if a=='K' else set())|({2,5} if b=='K' else set())))]
        if a!='K': s.append((a,frozenset({1,4})))
        if b!='K': s.append((b,frozenset({2,5})))
        specs.append(s)
def emb(Qp,b):
    r={}
    for m_,c_ in Qp.items():
        v=[0]*n
        for x_,l in zip(m_,sorted(b)): v[l]=x_
        r[tuple(v)]=c_
    return r
one={(0,)*n:1}; ph=lambda k,b:(one,{tuple(int(i==l) for i in range(n)):1 for l in b if l<3}) if k=='S' else (emb(fm.uf(b)[0],b),emb(fm.uf(b)[1],b))
base=fanpolys(fm,fo); uf=[]
for s in specs:
    L=[ph(*z) for z in s]; U=one; Fp={}
    for u,_ in L: U=pmul(U,u)
    for i,(u,g) in enumerate(L):
        q=g
        for j,(u2,_) in enumerate(L):
            if j!=i: q=pmul(q,u2)
        Fp=padd(Fp,q)
    uf.append((U,Fp))
base+=[z[1] for z in uf]+[padd(pmul(uf[i][1],uf[j][0]),pmul(uf[j][1],uf[i][0])) for i in range(9) for j in range(i)]; base=[q for q in base if len(q)>1]
def os_(s,w): return min(min(w[l] for l in b if l<3) if k=='S' else order(fm.uf(b)[1],[w[i] for i in sorted(b)])-order(fm.uf(b)[0],[w[i] for i in sorted(b)]) for k,b in s)
t0=time.time(); rs=enumrays(base,n,CAP); tv={(1,)*6}
for w in rs:
    for s in specs: o=os_(s,w); tv.add(tuple(x-o for x in w[:6]))
tv=sorted(tv,key=lambda w:(max(w)-min(w),sum(map(abs,w)),w)); TAG=f'f3h d={DD} ins={INS} cap={CAP} SK={KS}'
print(TAG,'rays',len(rs),'max entry',max(map(max,rs)),'vectors',len(tv),'setup',round(time.time()-t0),'s',flush=True)
rg=random.Random(7); al={l:rg.randrange(1,P) for l in range(6)}
ev=lambda md,v:orderd(T[md],{l:v[l] for l in range(6)},al)
if MODE0=='ctrl':
    bs=[]
    for v in tv:
        r,_=ev('bare',v)
        if min([q[0] for q in r]+[99])<=0: bs.append(v)
    print(TAG,'control bare: nonpositive on',len(bs),bs[:8],flush=True)
    for md in ('all','noA','noB','noC','noD','noE','noCD','altA','altC','altD','altE','oldC'):
        b=[(v,min([q[0] for q in ev(md,v)[0]]+[99])) for v in bs]; bad=[z for z in b if z[1]<=0]
        print(TAG,'control',md,'min',min(z[1] for z in b),'nonpositive',len(bad),bad[:2],'->','FAILS' if bad else 'ok',flush=True)
    sys.exit()
c_,nc=map(int,CHK.split('/')); mine=tv[c_::nc]; hist={}; bad=[]; up=dn=None; arg=[None,None]; k=0; t0=time.time(); LIM=float(os.environ.get('LIM','1e5'))
def out(fin): print(TAG,MODE0,'chunk',CHK,'DONE' if fin else 'partial',k,'of',len(mine),'min margin',min(hist,default=99),'hist',dict(sorted(hist.items())),'nonpositive',len(bad),bad[:8],'| d-4 upper',up,arg[0],'lower',None if dn is None else -dn,arg[1],'|',round(time.time()-t0),'s',flush=True)
for v in mine:
    if time.time()-t0>LIM: break
    g,rw=ev(MODE0,v); k+=1; b=min(min([q[0] for q in g]+[99]),99); hist[b]=hist.get(b,0)+1
    if b<=0: bad.append((v,b,rw))
    for m_,o in g:
        if 0<m_<10**4 and o>0 and (up is None or Fr(2*m_,o)<up): up=Fr(2*m_,o); arg[0]=(v,m_,o)
        if 0<m_<10**4 and o<0 and (dn is None or Fr(2*m_,-o)<dn): dn=Fr(2*m_,-o); arg[1]=(v,m_,o)
    if k%25==0: out(False)
out(k==len(mine))
