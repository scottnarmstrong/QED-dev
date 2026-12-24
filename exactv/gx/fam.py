"""export exact data of a family (parent, insertion and graph reduced families, elements, forests, soft lifts, block U,F) from the frozen scan code (read only)"""
import os,sys,pickle
from fractions import Fraction as Fr
W='../../fans/work'; os.chdir(W); sys.path.insert(0,W); os.environ['DIMD']='4'
X=sys.argv[1]; so=sys.stdout; sys.stdout=open(os.devnull,'w')
from sh import *; from uv import els; from run2 import named; from dens import Den; import sympy as S_
FO=dict(a="1 P Q A B AB PA QB",c="1 P Q",d="1 P Q A PA QA",f="1 P Q A PA QA",e="1 P A B AB PB D AD BD ABD E AE BE ABE DE ADE BDE ABDE",g="1 P Q A PA QA D AD",i="1 P A B PA PB C PC AC BC PAC PBC",j="1 P A PA C PC AC PAC D AD CD ACD",b="1 P B A PA BA D AD BD ABD E AE BE ABE DE ADE BDE ABDE")[X]
SEL=dict(b='A',g='A',j='A',e='B').get(X)
def table(N,V,m2,nu,tads):
    """exact version of lift + LFam: list of (a, [coefficients of d^k]) ; V flipped as in LFam"""
    nu=list(nu); N=[(tuple(3 if i in tads else z for i,z in enumerate(l)),[z*(-1)**(len(tads)%2) for z in cc]) for l,cc in N]
    for t in tads: nu[t]=3
    T=[]
    for l,c in N:
        sg=(-1)**(sum(l)%2); a=tuple(nu[i]-l[i] for i in range(9)); assert min(a)>=0
        c=[Fr(z)*sg for z in c]
        if any(c): T.append((a,c))
    V=[[-z for z in v] if v[3]==-1 else list(v) for v in V]
    return dict(V=V,m2=list(m2),nu=nu,T=T,tads=tads)
V,m2=geo(X); N0=numer('p',tokens(X),V,m2); nu=nuof(N0)
out=dict(name=X,FO=FO.split(),SEL=SEL); out['f']=table(N0,V,m2,nu,[i for i in range(3) if nu[i]==0])
f=lift(X,N0,V,m2,nu); f.x=X; e=els(f)
out['els']={k:(x.kind,tuple(sorted(x.set)),tuple(x.u)) for k,x in e.items()}
fo=named(e,FO); out['forests']=[tuple(x.name for x in t) for t in fo]; out['L']=f.L
if SEL:
    AB=tuple(sorted(e[SEL].set)); I,G_,V2,mm=reduced(X,AB,'p'); n2=[0 if i in AB else v for i,v in enumerate(nu)]
    out['AB']=AB; out['fI']=table(I,V2,mm,n2,[i for i in range(3) if n2[i]==0]); out['fG']=table(G_,V2,mm,n2,[i for i in range(3) if n2[i]==0])
# block U,F (fan.UF on the flipped parent geometry), for all blocks of all forests
from forest import blocks
BL={}
for t in fo:
    for b in blocks(f,t):
        bb=tuple(sorted(b)); BL[bb]=f.uf(b)
out['UF']={b:(dict(U),dict(F)) for b,(U,F) in BL.items()}
# soft lifts, exact in d (as nsd2.polyd, without reduction mod p)
src=open('nsd2.py').read(); a=src.index("SB=dict("); b=src.index("SB={k:polyd(*v)")
g_={}; exec("FAMILY=%r\n"%X+src[a:b],g_); SBspec=g_['SB']
def polyd(nm,lab,par,lines,soft):
    x=Den(nm,{lab:S_.Integer(1),par:S_.Integer(0)}) if lab!=par else Den(nm,{lab:S_.Integer(1)})
    keep=[i for i in range(len(par)) if par[i]]; mp_=dict(zip(keep,lines)); srt=sorted(lines)
    def conv(Pn):
        r={}
        for e_,c in Pn.items():
            v=[0]*len(srt)
            for i in keep: v[srt.index(mp_[i])]=e_[1+i]
            k=(tuple(v),e_[0]); r[k]=r.get(k,0)+Fr(int(c.numerator),int(c.denominator))
        return {k:v for k,v in r.items() if v}
    N,U=conv(x.N),conv(x.U); u=[-2 if l in soft else -1 for l in srt]
    wt=lambda m:sum(p*q for p,q in zip(m,u))
    ld=lambda Q:{k:c for k,c in Q.items() if wt(k[0])==min(wt(z[0]) for z in Q)}
    return dict(N=N,U=U,m=x.mm+2,lN=ld(N),lU=ld(U),ln=srt)
out['SB']={k:polyd(*v) for k,v in SBspec.items()}
if X in 'be': out['SB_incomplete']=True   # the remainder lift of D after E is not exported (cost measurement only)
sys.stdout=so
pickle.dump(out,open('../gx/fam_%s.pkl'%X,'wb'))
print(X,'terms',len(out['f']['T']),'fI',len(out.get('fI',{}).get('T',[])),'forests',out['forests'],'els',out['els'],'SB',{k:(len(v['N']),len(v['lN']),v['m']) for k,v in out['SB'].items()},'blocks',list(out['UF']))
