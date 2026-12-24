import pickle,sys,itertools
from polys import *; from afan import *
# order a0,a1,e3,e4,e5
n=5; a0,a1,e3,e4,e5=range(5); v=lambda *i:tuple(sorted(tuple(int(j==k) for j in range(n)) for k in i)); one=(0,)*n
s=v(a0,e3); tA=v(a1,e4,e5); sp=v(a1,e5); tB=v(a0,e3,e4); g=v(e4,e5); gp=v(e3,e4)
U=pa(pm(tA,s),pm(v(e4),sp)); Y0=pa(pm(v(e3),tA),pm(v(e4),v(a1))); Y1=pa(pm(v(e5),tB),pm(v(e4),v(a0))); TA1=tuple(sorted(tA+(one,)))
W0=pa(pm(v(a0),v(a1)),pm(v(e3),v(e5)))      # |y0-z0| <= e4 W0/(U s)
xs=(v(e3),(s,)); xg=(g,(tA,)); xsp=(v(e5),(sp,)); xgp=(gp,(tB,)); xa=(v(a1),()); ALL=[xs,xg,xsp,xgp]
eta=float(sys.argv[1]) if len(sys.argv)>1 else 0; ps=(2-eta,2+eta) if eta else (2,); N=20
import time; t0=time.time(); F=Fan(n,[s,tA,sp,tB,U,Y0,Y1,TA1,W0],ALL+[xa]); print(round(time.time()-t0),'s')
G=pickle.load(open('G2a.pkl','rb')); go=lambda mu,pw,ex:min(F.kap(mu,pw(p),ex,N) for p in ps); res=[]
AF={(0,0,3,1,0),(0,0,3,2,0)}; BF={(3,0,0,0,1),(3,0,0,0,2)}; assert AF|BF<=set(G) and {k for k in G if k[2]==3}==AF and {k for k in G if k[0]==3}==BF
for k in G:
    if k in AF or k in BF: continue
    k0,k1,k2,l0,l1=k
    res.append((go((0,0,1,1+k1,1),lambda p:[(U,-p-k0-k1-k2-l0-l1),(tA,k0),(tB,k2),(Y0,l0),(Y1,l1)],ALL),'rest',k))
M=(0,0,1,1,1)
def add(M,x): M=list(M); [M.__setitem__(i,M[i]+c) for i,c in x.items()]; return tuple(M)
ex1=[xs,xg]
for l in (1,2):
    # (a) U^-p - U0^-p : p*(U-U0)/U * U0^-p r11^3 y0^l
    res.append((go(add(M,{e4:1}),lambda p:[(s,-p),(tA,-p),(sp,1),(U,-1-3-l),(tB,3),(Y0,l)],ALL),'A(a)',l))
    # (b) r11^3 - tA^-3 <= 3 r11^2 e4^2/(U tA), y0^l
    res.append((go(add(M,{e4:2}),lambda p:[(s,-p),(tA,-p-1),(U,-1-2-l),(tB,2),(Y0,l)],ALL),'A(b)',l))
    # (d) T_A * |exp(-theta)-exp(-a1)|
    for x in (xg,xa): res.append((go(add(M,{e3:l}),lambda p:[(s,-p-l),(tA,-p-3+1),(TA1,-1)],[xs,x]),'A(d)',l))
# (c) h(y0)-h(z0)
res.append((go(add(M,{e4:1}),lambda p:[(s,-p-1),(tA,-p-3),(U,-1),(W0,1)],ALL),'A(c)',0))
res.sort(key=lambda z:z[0][0]); print(len(res),'terms')
for z in res[:12]: print(round(z[0][0],4),[int(q) for q in z[0][1]],*z[1:])
print('nonpositive',sum(z[0][0]<=1e-9 for z in res))
# controls
if 'NOCTL' not in globals():
  for k in sorted(AF): print('control: unsubtracted',k,go(M,lambda p:[(U,-p-3-k[3]),(tB,3),(Y0,k[3])],ALL)[0])
