"""f3h with undamped soft terms: ray margins. args: cap start limit seconds"""
import sys,time; CAP=int(sys.argv[1]); ST=int(sys.argv[2]); LIM=float(sys.argv[3]); MODE=sys.argv[4] if len(sys.argv)>4 else 'all'
from hC2 import *; import ser; from ser import *; from ser import num
from f1b_new import m1,x1b
f2=pa(mono(3072,x2=1),mono(-1536,x2=3)); Df=pm(pm(f2,D3),pa(pm(x1b,D3),m1)); DA=pm(pm(f2,D3),m1); CDb=lin((e8(pm(f2,pm(pm(D3,D3),x1b))),1),(e8(pm(f2,pm(pm(D3,D3),m1)),1),-1))
s8=lambda p:{(k[2],k[3],k[0],k[1],k[4],k[5],k[7],k[6]):v for k,v in p.items()}
n8=lambda p:num(e8(p))
g=[('1',1,n8(c),(0,1)),('A',-1,n8(A_),(1,)),('B',-1,n8(B_),(0,)),('AB',1,n8(AB_),())]
DD=[('D',-1,n8(Df),(0,)),('DA',1,n8(DA),()),('E',-1,num(s8(e8(Df))),(1,)),('EB',1,num(s8(e8(DA))),())]
CT_=[('C',-1,num(CC),())]; CD=[('CD',1,num(CDb),()),('CE',1,num(s8(CDb)),())]
T=dict(all=g+DD+CT_+CD,bare=g[:1],uv=g,noC=g+DD,noCD=g+DD+CT_)[MODE]
nu={0:1,1:1,2:1,3:4,4:2,5:2}
import uv,random
from forest import *
import forest
fm=uv.Fam('h'); e=uv.els(fm); named=lambda s:[tuple(e[q] for q in t) if t!='1' else () for t in s.split()]
fo=named("1 A B AB C AC BC ABC D AD BD ABD E AE BE ABE DC ADC EC BEC"); rs=enumrays(fanpolys(fm,fo),6,CAP); tv=sorted(testvecs(fm,fo,rs),key=lambda w:(max(w)-min(w),w))
rg=random.Random(7); al={l:rg.randrange(1,ser.P) for l in range(6)}; t0=time.time(); mn=99; bad=[]; hist={}; n=0
for v in tv[ST:]:
    if time.time()-t0>LIM: break
    w={l:v[l] for l in range(6)}; b,rw=ser.order(T,w,al,2,nu); n+=1; mn=min(mn,b); b=min(b,99); hist[b]=hist.get(b,0)+1
    if b<=0: bad.append((v[:6],b,rw))
print(MODE,'rays',len(rs),'vectors',len(tv),'done',ST,'to',ST+n,'min margin',mn,'hist',dict(sorted(hist.items())),'nonpositive',len(bad),bad[:8],round(time.time()-t0),'s',flush=True)
