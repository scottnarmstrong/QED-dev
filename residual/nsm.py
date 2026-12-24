"""Three-loop margins (d=4) with the new soft terms: damping replaced by (full lift of the plain label)/(its leading soft part)."""
import sys, json, os
FAMILY=sys.argv[1]; CAP=int(sys.argv[2]); OSM=sys.argv[3]=='os'; CH,NCH=map(int,sys.argv[4].split('/')); sys.argv=['x']
import forest
from run2 import *
from dens import Den, sp as S_
import two_k
def polyd(nm,lab,par,lines,soft):
    x=Den(nm,{lab:S_.Integer(1),par:S_.Integer(0)}) if lab!=par else Den(nm,{lab:S_.Integer(1)})
    keep=[i for i in range(len(par)) if par[i]]; mp_=dict(zip(keep,lines)); srt=sorted(lines); 
    def conv(Pn):
        r={}
        for e,c in Pn.items():
            v=[0]*len(srt)
            for i in keep: v[srt.index(mp_[i])]=e[1+i]
            c=c*4**e[0]; assert c.denominator==1; r[tuple(v)]=r.get(tuple(v),0)+int(c)
        return {k:v for k,v in r.items() if v}
    N,U=conv(x.N),conv(x.U); u=[-2 if l in soft else -1 for l in srt]
    ld=lambda Q:{e:c for e,c in Q.items() if sum(a*b for a,b in zip(e,u))==min(sum(a*b for a,b in zip(z,u)) for z in Q)}
    print('  soft block',srt,'numerator terms',len(N),'signs',{c>0 for c in N.values()},'U power',x.mm); return dict(N=N,U=U,m=x.mm+2,lN=ld(N),lU=ld(U),ln=srt)
SB=dict(j={(0,3):('1a',(1,2),(1,3),(0,3),(0,)),(1,4):('1a',(1,2),(1,3),(1,4),(1,)),(0,1,3,4):('2b',(1,1,2,2,0),(1,1,3,3,0),(0,1,3,4),(0,1))},
        g={(0,1,3,4,6):('2a',(1,1,1,2,1),(1,1,2,3,2),(0,1,3,4,6),(0,1))},
        i={(0,3):('1a',(1,2),(1,3),(0,3),(0,))},
        b={(1,5):('1a',(1,2),(1,3),(1,5),(1,)),(0,1,3,4,5):('2a',(1,1,1,1,2),(1,1,2,2,3),(0,1,3,4,5),(0,1))},
        h={(0,3):('1a',(1,2),(1,4),(0,3),(0,)),(0,1,3,4):('2b',(1,1,3,1,0),(1,1,4,2,0),(0,1,3,4),(0,1)),(0,2,3,5):('2b',(1,1,3,1,0),(1,1,4,2,0),(0,2,3,5),(0,2))})[FAMILY]
SB={k:polyd(*v) for k,v in SB.items()}
if FAMILY=='b':   # remainder of D after E: lift of 1/(D3 D4), both lines with the same momentum
    q0=polyd('1a',(1,2),(1,4),(0,3),(0,)); q={}
    from math import comb
    def spl(Q):
        r={}
        for (a,b),c in Q.items():
            for i in range(b+1): r[(a,i,b-i)]=r.get((a,i,b-i),0)+c*comb(b,i)
        return r
    SB[(0,3,4)]=dict(N=spl(q0['N']),U=spl(q0['U']),lN=spl(q0['lN']),lU=spl(q0['lU']),m=q0['m'],ln=[0,3,4])
def damp(f,els_,w,al,k):
    o=0;c=[1]+[0]*(K-1)
    for b in blocks(f,els_):
        if any(e.kind=='IR' and b<=e.set for e in els_):
            t=tuple(sorted(b))
            if t not in SB: 
                if any(e.kind=='UV' and b<=e.set for e in els_): continue
                raise Exception(t)
            q=SB[t]; o1,c1=pser(q['N'],q['ln'],w,al); o2,c2=pser(q['U'],q['ln'],w,al); o3,c3=pser(q['lN'],q['ln'],w,al); o4,c4=pser(q['lU'],q['ln'],w,al); m=q['m']
            for z in (c1,c2,c3,c4): assert z[0]
            o+=o1-m*o2-o3+m*o4; c=smul(c,smul(smul(c1,spow(c2,-m)),smul(sinv(c3),spow(c4,m))))
    return o,c
forest.damp=damp
_fp=fanpolys
def fanpolys2(f,fo):
    ps=_fp(f,fo); ix={l:i for i,l in enumerate(f.L)}
    for q in SB.values():
        for Pn in (q['N'],q['lN']):
            r={}
            for e,c in Pn.items():
                v=[0]*len(f.L)
                for a,l in zip(e,q['ln']): v[ix[l]]=a
                r[tuple(v)]=c
            if len(r)>1: ps.append(r)
    return ps
FO=dict(g="1 P Q A PA QA D AD",i="1 P A B PA PB C PC AC BC PAC PBC",j="1 P A PA C PC AC PAC D AD CD ACD",b="1 P B A PA BA D AD BD ABD E AE BE ABE DE ADE BDE ABDE")[FAMILY]

import time
LIM=float(sys.argv_lim) if hasattr(sys,'argv_lim') else 60
f,e=setup(FAMILY,OSM); fo=named(e,FO); t0=time.time(); rs=enumrays(fanpolys2(f,fo),len(f.L),CAP); random.Random(1).shuffle(rs)
tv=[w for w in testvecs(f,fo,rs)]; tv.sort(key=lambda w:(max(w)-min(w),sum(map(abs,w)),w)); mine=tv[CH::NCH]; print(FAMILY,'os' if OSM else 'K','rays',len(rs),'test vectors',len(tv),'chunk',len(mine),'setup',round(time.time()-t0),flush=True)
t0=time.time(); mn=99; bad=[]; n=0; hist={}
for w in mine[int(os.environ.get("ST","0")):]:
    if time.time()-t0>LIM: break
    b,raw_,g,l=value(f,fo,w,1); n+=1; mn=min(mn,b); hist[b]=hist.get(b,0)+1
    if b<=0: bad.append(([w[i] for i in f.L],b,raw_))
print('done',n,'of',len(mine),'spread reached',max(w)-min(w),'min margin',mn,'hist',dict(sorted(hist.items())),'nonpositive',len(bad),bad[:10],round(time.time()-t0),'s',flush=True)
