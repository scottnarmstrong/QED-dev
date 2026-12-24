import json; from run2 import *
FO=dict(a="1 P Q A B AB PA QB",b="1 P B A PA BA D AD BD ABD E AE BE ABE DE ADE BDE ABDE",c="1 P Q",d="1 P Q A PA QA",
 e="1 P A B AB PB D AD BD ABD E AE BE ABE DE ADE BDE ABDE",f="1 P Q A PA QA",g="1 P Q A PA QA D AD",
 i="1 P A B PA PB C PC AC BC PAC PBC",j="1 P A PA C PC AC PAC D AD CD ACD")
x=sys.argv[1]; cap=int(sys.argv[2]); f,e=setup(x,False); fo=named(e,FO[x]); n=len(f.L); t=time.time()
ps_=fanpolys(f,fo); rs=enumrays(ps_,n,cap)
if n==8 and x!='c':
    from cone import conerays,isray
    a_=set(rs)
    for sd in (1,2,3): a_|={w for w in conerays(ps_,n,9999,sd,60)[0] if w not in a_ and isray(ps_,w)}; print(x,'after cone sample',sd,len(a_),flush=True)
    rs=sorted(a_)
1; print(x,'cap',cap,'rays',len(rs),'max',max(map(max,rs)),round(time.time()-t),'s',flush=True)
rg=random.Random(8); extra=set()
while len(extra)<40:
    w=[rg.randrange(5) for _ in f.L]; m=min(w); extra.add(tuple(z-m for z in w))
res={}
for nm_,ps in (('rays',rs),('random',extra)):
    tv=testvecs(f,fo,ps); mn=99;rat=99;arg=None
    for w in tv:
        for sd in (1,2):
            if sd==2 and raw>0: continue
            b,raw,_,_=value(f,fo,w,sd); ww=[w[i] for i in f.L]; sp=max(ww)-min(ww) or 1
            mn=min(mn,b); q=min(b,3)/sp
            if q<rat: rat=q;arg=(ww,b)
    print(x,nm_,'vectors',len(tv),'min margin',mn,'min margin/spread >=',round(rat,4),arg,round(time.time()-t),'s',flush=True)
