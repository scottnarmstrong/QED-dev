"""Three-loop margins (d=4) with the new soft terms: damping replaced by (full lift of the plain label)/(its leading soft part)."""
import sys, json, os
FAMILY=sys.argv[1]; CAP=int(sys.argv[2]); OSM=sys.argv[3]=='os'; CH,NCH=map(int,sys.argv[4].split('/')); sys.argv=['x']
import forest
DIMD=int(os.environ.get('DIMD','987654321'))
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
            c=c*DIMD**e[0]; c=int(c.numerator)*pow(int(c.denominator),(1<<61)-3,(1<<61)-1); r[tuple(v)]=(r.get(tuple(v),0)+c)%((1<<61)-1)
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
forest.DD=DIMD%P if 'P' in dir() else DIMD
exec(compile('def term(f,els,w,seed,k=4,cut=2):\n    """dict order->coefficient (valid up to the lowest order + K-1), key (const Phi, lead U)"""\n    os_=[e for e in els if getattr(e,\'os\',None)]\n    one=(1,)*9; al=f.eng([0]*9,seed)[3]; tot={}; hi=99\n    lead=1\n    for b in blocks(f,els):\n        o,c=pser(f.uf(b)[0],sorted(b),w,al); lead=lead*c[0]%P\n    for r in range(len(os_)+1):\n        for sub in itertools.combinations(os_,r):\n            # each e in sub: rho_e * M*, M* from two auxiliary points\n            pre_o=0; pre=[1]+[0]*(K-1); w2=list(w)\n            for e in sub:\n                g_,q_=e.os; w2[g_]=w2[q_]=0\n                p1,p2={(1,0):al[g_],(0,1):al[q_]},{(0,1):al[q_]}\n                oU,cU=pser({(1,0):1,(0,1):1},(g_,q_),w,al); oq,cq=pser({(0,1):1},(g_,q_),w,al)\n                ox=oq-oU; x=smul(cq,sinv(cU)); X=[0]*K\n                for i in range(K-min(ox,K)): X[i+ox]=x[i]\n                onepx=[(1+X[0]*(DD-2)*inv(2))%P]+[z*(DD-2)*inv(2)%P for z in X[1:]]; twomx=[(2-X[0])%P]+[-z%P for z in X[1:]]\n                # rho = (1+x) x (2-x) U^-2 , times alpha^nu measure w_g+2w_q, relative alpha coefficients handled in aux\n                pre_o+=w[g_]+2*w[q_]+ox-2*oU; pre=smul(pre,smul(smul(onepx,smul(x,twomx)),spow(cU,-2)))\n            for ch in itertools.product((0,1),repeat=len(sub)):\n                mu=[1]*9; fac=1\n                for e,c_ in zip(sub,ch):\n                    g_,q_=e.os; xs=[]\n                    for m in (2,3): xs.append(m*al[q_]*inv(al[g_]+m*al[q_])%P)\n                    U3=[pow(al[g_]+m*al[q_],3,P) for m in (2,3)]\n                    A=[(1+(DD*DD-4)*inv(4)*z)%P for z in xs]; B=[(3*z-2)%P for z in xs]\n                    dt=(A[0]*B[1]-A[1]*B[0])%P\n                    fac=fac*(B[1]*U3[0] if c_==0 else -B[0]*U3[1])*inv(dt)%P\n                    mu[q_]=(2,3)[c_]\n                rr,_,_=raw(f,els,w2,seed,cut+max(0,-pre_o),mu)\n                if rr is None: continue\n                acc(tot,rr[0]+pre_o,[z*fac%P for z in smul(rr[1],pre)]); hi=min(hi,rr[0]+pre_o+K-1)\n    if not tot: return None\n    o0=min(tot); ser=[tot.get(o0+i,0) if o0+i<=hi else 0 for i in range(K)]; ph0=0\n    for o,q in phi(f,els,w,al):\n        assert o>=0\n        q=[0]*min(o,K)+q[:max(0,K-o)]; ph0=(ph0+q[0])%P; ser=smul(ser,sexp([0]+[-z%P for z in q[1:]]))\n    o,q=damp(f,els,w,al,k); ser=smul(ser,q)\n    return o0+o,ser,ph0,lead\n','termd','exec'),forest.__dict__)
print('generic-d on-shell shapes installed, d =',DIMD,flush=True)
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
f=Fam(FAMILY,DIMD); e=els(f)
if OSM:
    for k_ in OS.get(FAMILY,''): e[k_].os=tuple(sorted(e[k_].set))
fo=named(e,FO); t0=time.time(); rs=enumrays(fanpolys2(f,fo),len(f.L),CAP); random.Random(1).shuffle(rs)
tv=[w for w in testvecs(f,fo,rs)]; tv.sort(key=lambda w:(max(w)-min(w),sum(map(abs,w)),w)); mine=tv[CH::NCH]; print(FAMILY,'os' if OSM else 'K','rays',len(rs),'test vectors',len(tv),'chunk',len(mine),'setup',round(time.time()-t0),flush=True)
t0=time.time(); mn=99; bad=[]; n=0; hist={}
for w in mine[int(os.environ.get("ST","0")):]:
    if time.time()-t0>LIM: break
    b,raw_,g,l=value(f,fo,w,1); n+=1; mn=min(mn,b); hist[b]=hist.get(b,0)+1
    if b<=0: bad.append(([w[i] for i in f.L],b,raw_))
print('done',n,'of',len(mine),'spread reached',max(w)-min(w),'min margin',mn,'hist',dict(sorted(hist.items())),'nonpositive',len(bad),bad[:10],round(time.time()-t0),'s',flush=True)
