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
        e={(0,3):('1a',(1,2),(1,3),(0,3),(0,)),(0,2,3,5,6):('2a',(1,1,1,1,2),(1,1,2,2,3),(2,0,6,5,3),(0,2))},
        b={(1,5):('1a',(1,2),(1,3),(1,5),(1,)),(0,1,3,4,5):('2a',(1,1,1,1,2),(1,1,2,2,3),(0,1,3,4,5),(0,1))},
        h={(0,3):('1a',(1,2),(1,4),(0,3),(0,)),(0,1,3,4):('2b',(1,1,3,1,0),(1,1,4,2,0),(0,1,3,4),(0,1)),(0,2,3,5):('2b',(1,1,3,1,0),(1,1,4,2,0),(0,2,3,5),(0,2))}).get(FAMILY,{})
SB={k:polyd(*v) for k,v in SB.items()}
if FAMILY in 'be':   # remainder of D after E: lift of 1/(D3 D4), both lines with the same momentum
    q0=polyd('1a',(1,2),(1,4),(0,3),(0,)); q={}
    from math import comb
    def spl(Q):
        r={}
        for (a,b),c in Q.items():
            for i in range(b+1): r[(a,i,b-i)]=r.get((a,i,b-i),0)+c*comb(b,i)
        return r
    SB[(0,3,4) if FAMILY=='b' else (2,5,6)]=dict(N=spl(q0['N']),U=spl(q0['U']),lN=spl(q0['lN']),lU=spl(q0['lU']),m=q0['m'],ln=[0,3,4] if FAMILY=='b' else [2,5,6])
HD=(DIMD-4)*inv(2)%P if os.environ.get('UP','1')=='1' else 0
def npow(x,q):   # (x/x[0])^q in F_p[[s]]
    i0=inv(x[0]); a=[z*i0%P for z in x]; r=[1]+[0]*(K-1)
    for n in range(1,K): r[n]=inv(n)*sum((q*j-(n-j))*a[j]*r[n-j] for j in range(1,n+1))%P
    return r
forest.SHG=os.environ.get('SHAPE','g')=='g'; forest.npow=npow; forest.HD=HD
_src=__import__('inspect').getsource(forest.raw); assert 'smul(c,spow(dd,-2))' in _src
exec(_src.replace('smul(c,spow(dd,-2))','smul(smul(c,spow(dd,-2)),npow(dd,-HD))'),forest.__dict__); raw=forest.raw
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
            o+=o1-m*o2-o3+m*o4; c=smul(c,smul(smul(c1,spow(c2,-m)),smul(sinv(c3),spow(c4,m)))); c=smul(c,smul(npow(c2,-HD),npow(c4,HD)))
    return o,c
forest.damp=damp
forest.DD=DIMD%P if 'P' in dir() else DIMD
exec(compile('def term(f,els,w,seed,k=4,cut=2):\n    """dict order->coefficient (valid up to the lowest order + K-1), key (const Phi, lead U)"""\n    os_=[e for e in els if getattr(e,\'os\',None)]\n    one=(1,)*9; al=f.eng([0]*9,seed)[3]; tot={}; hi=99\n    lead=1; lO=0\n    dmp_o=min(0,damp(f,els,w,al,k)[0])\n    for b in blocks(f,els):\n        o,c=pser(f.uf(b)[0],sorted(b),w,al); lead=lead*c[0]%P; lO+=o\n    for r in range(len(os_)+1):\n        for sub in itertools.combinations(os_,r):\n            # each e in sub: rho_e * M*, M* from two auxiliary points\n            pre_o=0; pre=[1]+[0]*(K-1); w2=list(w)\n            for e in sub:\n                g_,q_=e.os; w2[g_]=w2[q_]=0\n                p1,p2={(1,0):al[g_],(0,1):al[q_]},{(0,1):al[q_]}\n                oU,cU=pser({(1,0):1,(0,1):1},(g_,q_),w,al); oq,cq=pser({(0,1):1},(g_,q_),w,al)\n                ox=oq-oU; x=smul(cq,sinv(cU)); X=[0]*K\n                for i in range(K-min(ox,K)): X[i+ox]=x[i]\n                onepx=[(1+X[0]*(DD-2)*inv(2))%P]+[z*(DD-2)*inv(2)%P for z in X[1:]]; twomx=[(2-X[0])%P]+[-z%P for z in X[1:]]\n                # rho = (1+x) x (2-x) U^-2 , times alpha^nu measure w_g+2w_q, relative alpha coefficients handled in aux\n                pre_o+=w[g_]+2*w[q_]+ox-2*oU; pre=smul(pre,smul(smul(onepx,smul(x,twomx)),smul(spow(cU,-2),npow(cU,-HD))))\n            for ch in itertools.product((0,1),repeat=len(sub)):\n                mu=[1]*9; fac=1\n                for e,c_ in zip(sub,ch):\n                    g_,q_=e.os; xs=[]\n                    for m in (2,3): xs.append(m*al[q_]*inv(al[g_]+m*al[q_])%P)\n                    U3=[pow(al[g_]+m*al[q_],3,P) for m in (2,3)]\n                    A=[(1+(DD*DD-4)*inv(4)*z)%P for z in xs]; B=[((DD+2)*z-4)*inv(2)%P if SHG else (3*z-2)%P for z in xs]\n                    dt=(A[0]*B[1]-A[1]*B[0])%P\n                    fac=fac*(B[1]*U3[0] if c_==0 else -B[0]*U3[1])*inv(dt)%P\n                    mu[q_]=(2,3)[c_]\n                rr,_,_=raw(f,els,w2,seed,cut+max(0,-pre_o-dmp_o),mu)\n                if rr is None: continue\n                acc(tot,rr[0]+pre_o,[z*fac%P for z in smul(rr[1],pre)]); hi=min(hi,rr[0]+pre_o+K-1)\n    if not tot: return None\n    o0=min(tot); ser=[tot.get(o0+i,0) if o0+i<=hi else 0 for i in range(K)]; ph0=0\n    for o,q in phi(f,els,w,al):\n        assert o>=0\n        q=[0]*min(o,K)+q[:max(0,K-o)]; ph0=(ph0+q[0])%P; ser=smul(ser,sexp([0]+[-z%P for z in q[1:]]))\n    o,q=damp(f,els,w,al,k); ser=smul(ser,q)\n    return o0+o,ser,ph0,(lead,lO)\n','termd','exec'),forest.__dict__)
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
FO=dict(a="1 P Q A B AB PA QB",c="1 P Q",d="1 P Q A PA QA",f="1 P Q A PA QA",e="1 P A B AB PB D AD BD ABD E AE BE ABE DE ADE BDE ABDE",g="1 P Q A PA QA D AD",i="1 P A B PA PB C PC AC BC PAC PBC",j="1 P A PA C PC AC PAC D AD CD ACD",b="1 P B A PA BA D AD BD ABD E AE BE ABE DE ADE BDE ABDE")[FAMILY]

import time
LIM=float(os.environ.get('LIM','60'))
f=Fam(FAMILY,DIMD); e=els(f)
if OSM:
    for k_ in OS.get(FAMILY,''): e[k_].os=tuple(sorted(e[k_].set))

def lincheck(n=6):      # leading A coefficient times V^3 linear in x (3 points) at this d: basis for the mass shape
    rg=random.Random(4); out=[]
    for k_ in OS.get(FAMILY,''):
        E=e[k_]; g_,q_=sorted(E.set)
        for t in named(e,FO):
            if E not in t: continue
            for _ in range(n):
                w=[rg.randrange(3) for _ in range(9)]; w[g_]=w[q_]=0; al=f.eng([0]*9,1)[3]; pts=[]
                for m in (2,3,5):
                    mu=[1]*9; mu[q_]=m; rr=raw(f,t,w,1,2,mu)[0]
                    if rr is None: pts.append((0,0)); continue
                    V=(al[g_]+m*al[q_])%P; pts.append((m*al[q_]*inv(V)%P,rr[1][0]*pow(V,3,P)%P))
                (x1,y1),(x2,y2),(x3,y3)=pts; out.append(((y1-y2)*(x1-x3)-(y1-y3)*(x1-x2))%P==0)
    return out
if os.environ.get('LINCHK') and OS.get(FAMILY):
    q=lincheck(); print(FAMILY,'d',DIMD,'A-block coefficient linear in x:',sum(q),'of',len(q),flush=True); sys.exit()
fo=named(e,os.environ.get('FOR',FO)); t0=time.time(); rs=enumrays(fanpolys2(f,fo),len(f.L),CAP)
from fractions import Fraction as Fr
def value2(fo,w,seed=1,coef=None,pool=False):
    """per class (constant exponential, leading U, order of U): lower bound of the order at U^-2 (exact if a nonzero coefficient lies in the common window); returns list (m,ordU,exact), termwise min"""
    grp={}; st={}; raw_=99
    for ii,t_ in enumerate(fo):
        if ordphi(f,t_,w)<0: continue
        t=forest.term(f,t_,w,seed)
        if t is None: continue
        v,ser,key,ul=t; k_=(key,) if pool else (key,ul); g=grp.setdefault(k_,{}); st[k_]=min(st.get(k_,999),v); sg=(-1)**len(t_)*(coef or {}).get(ii,1)
        for i,z in enumerate(ser):
            if z: g[v+i]=(g.get(v+i,0)+sg*z)%P; raw_=min(raw_,v+i)
    out=[]
    for k_,g in grp.items():
        top=st[k_]+K; nz=[o for o in g if g[o] and o<top]; m=min(nz) if nz else top; out.append((m,None if pool else k_[1][1],bool(nz)))
    return out,raw_
tv=testvecs(f,fo,rs); tv.sort(key=lambda w:(max(w)-min(w),sum(map(abs,w)),w)); pr=lambda w:[w[i] for i in f.L]
TAG=f"f3{FAMILY} d={DIMD} shape={os.environ.get('SHAPE','g')} cap={CAP}"
if os.environ.get('CONE'):      # rays from sampled maximal cones, no bound on entries
    from cone import conerays,isray
    ps_=fanpolys2(f,fo); a_=set(rs); n0=len(a_)
    for sd in (1,2): a_|={w for w in conerays(ps_,len(f.L),9999,sd,int(os.environ['CONE']))[0] if w not in a_ and isray(ps_,w)}
    print('cone sampling added',len(a_)-n0,'rays to',n0,'max entry',max(map(max,a_)),flush=True); rs=sorted(a_); tv=testvecs(f,fo,rs); tv.sort(key=lambda w:(max(w)-min(w),sum(map(abs,w)),w))
if os.environ.get('CTRL'):
    base=[w for w in tv if min([q[0] for q in value2([()],w)[0]]+[99])<=0]; print(TAG,'control bare: nonpositive on',len(base),'of',len(tv),'vectors',sorted({min(q[0] for q in value2([()],w)[0]) for w in base}),[pr(w) for w in base][:9],flush=True)
    def rep(lab,fo_,coef=None,vs=base):
        b=[]; mn=99
        for w in vs:
            m=min([q[0] for q in value2(fo_,w,1,coef)[0]]+[99]); mn=min(mn,m)
            if m<=0: b.append((pr(w),m))
        print(TAG,'control',lab,': vectors',len(vs),'min',mn,'nonpositive',len(b),b[:3],'->','FAILS as it should' if b else ('ok' if lab.startswith('none') else 'DID NOT FAIL'),flush=True)
    rep('full forest, completion coefficient +1' if os.environ.get('ALTC') else 'none (full forest)',fo)
    if os.environ.get('ALTC'): sys.exit()
    names=FO.split()
    for q in sorted({c for t in names for c in t if c!='1'}): rep('element '+q+' removed',[t for t,n_ in zip(fo,names) if q not in n_])
    for i in range(1,len(fo)):
        if len(names[i])==1: rep('coefficient of term '+names[i]+' times 8/7',fo,{i:8*inv(7)%P})
    sys.exit()
mine=tv[CH::NCH]; t0=time.time(); hist={}; bad=[]; up=dn=None; n=0; npool=0; ninex=0; arg=[None,None]
print(TAG,'chunk',f'{CH}/{NCH}','rays',len(rs),'max entry',max(map(max,rs)),'vectors',len(tv),'mine',len(mine),flush=True)
def out(fin):
    print(TAG,'chunk',f'{CH}/{NCH}','DONE' if fin else 'partial',n,'of',len(mine),'min margin',min(hist),'hist',dict(sorted(hist.items())),'nonpositive',len(bad),bad[:8],'| d-4 upper',up,arg[0],'lower',None if dn is None else -dn,arg[1],'| pooled-only cancellations',npool,'| lower-bound only',ninex,round(time.time()-t0),'s',flush=True)
for w in mine:
    if time.time()-t0>LIM: break
    q,rw=value2(fo,w); n+=1
    if not q: hist[99]=hist.get(99,0)+1; continue
    b=min(q)[0]; hist[b]=hist.get(b,0)+1; ninex+=not min(q)[2]
    if b<=0: bad.append((pr(w),b,rw))
    for m,o,ex in q:
        if m>0 and o>0 and (up is None or Fr(2*m,o)<up): up=Fr(2*m,o); arg[0]=(pr(w),m,o)
        if m>0 and o<0 and (dn is None or Fr(2*m,-o)<dn): dn=Fr(2*m,-o); arg[1]=(pr(w),m,o)
    if b<=0 or os.environ.get('POOL'): npool+=min(x[0] for x in value2(fo,w,1,None,True)[0])>b
    if n%25==0: out(False)
out(True)
