"""Sharp-damping ray margins. scan.py FAMILY CAP i/n ; env DIMD, LIM, CTRL=1, INS (true|half|zero|sharpmass|literal), PAORD=wrong, CONE=sec, FOX, VERB
Term of forest S with SE block A in S: raw(S) with sharp exponents  +  2I_{S-A}*[ (f/2 w + rho/2) e^{-Phi_A} - f/2 w e^{-a_A} ]  (I = true insertion on A's line, exact label table)."""
import os,sys,time
FAMILY,CAP,CHK=sys.argv[1],int(sys.argv[2]),sys.argv[3]; os.environ.setdefault('DIMD','987654321')
_src=open('nsd2.py').read(); _a=_src.index("def polyd("); _b=_src.index("HD=(DIMD-4)")
from sh import *; from uv import els,UVS,IRS,UVel; from run2 import named; from dens import Den,sp as S_; from fractions import Fraction as Fr
SB={}                                                # soft plain-label lifts SB at this d
INS=os.environ.get('INS','true'); PAW=os.environ.get('PAORD')=='wrong'
KIND=os.environ.get('KIND','S')
FO={'2a':'1 A B P PA PB','2b':'1 A P PA'}; FO.update(a="1 P Q A B AB PA QB",c="1 P Q",d="1 P Q A PA QA",f="1 P Q A PA QA",e="1 P A B AB PB D AD BD ABD E AE BE ABE DE ADE BDE ABDE",g="1 P Q A PA QA D AD",i="1 P A B PA PB C PC AC BC PAC PBC",j="1 P A PA C PC AC PAC D AD CD ACD",b="1 P B A PA BA D AD BD ABD E AE BE ABE DE ADE BDE ABDE")
FO=FO[FAMILY]
FO=os.environ.get('FOX',FO); SEL={'2b':'A'}.get(FAMILY)
V,m2=geo(FAMILY); N0=numer(KIND,tokens(FAMILY),V,m2); nu_=nuof(N0)
if FAMILY=='2b': nu_[4]=max(2,nu_[4])      # block A must have parent powers (1,2), the representation of the density f_d w+rho_d
if os.environ.get('NU4RAW'): nu_=nuof(N0)
f=lift(FAMILY,N0,V,m2,nu_); f.x=FAMILY; e={k:UVel(f,v) for k,v in {'2a':dict(A=(1,4,5),B=(0,3,4),P=(0,1,3,4,5)),'2b':dict(A=(1,4),P=(0,1,3,4))}[FAMILY].items()}; fc=(DD*DD-4)*inv(4)%P; cG=(DD-2)**2*inv(2*(DD-1))%P
if SEL:
    AB_=tuple(sorted(e[SEL].set)); _,fI,fG=triple(FAMILY,AB_,KIND,nu_); eR={}
    for k,x_ in e.items():
        if k!=SEL: eR[k]=El(x_.kind,[l for l in x_.set if l not in AB_],[0 if i in AB_ else u for i,u in enumerate(x_.u)]); eR[k].name=k
for k,x_ in e.items(): x_.name=k
def shb(b,els_):    # smallest UV element containing block b
    q=[x_ for x_ in els_ if x_.kind=='UV' and b<=x_.set]; return min(q,key=lambda z:len(z.set)) if q else None
def parts(els_):    # [(which, spec)] ; spec: tuple of (kind,block)
    base=[('S' if shb(b,els_) else 'F',b) for b in blocks(f,els_)]; r=[('lead',base)]
    if SEL and e[SEL] in els_ and INS!='sharpmass' and not (PAW and any(x_.kind=='UV' and x_.set>e[SEL].set for x_ in els_)):
        A=frozenset(AB_); assert ('S',A) in base; r+=[('os',[('F' if b==A else k,b) for k,b in base]),('fw',[('O' if b==A and INS=='literal' else k,b) for k,b in base])]
    return r
def expo(s,w,al):
    k,b=s; ln=sorted(b)
    if k=='S': return pser({tuple(int(i==j) for i in range(len(ln))):1 for j,l in enumerate(ln) if l<3},ln,w,al)
    U,Fp=f.uf(b); ou,cu=pser(U,ln,w,al); of_,cf=pser(Fp,ln,w,al); return of_-ou,smul(cf,sinv(cu))
def ordspec(spec,w):
    r=[]
    for k,b in spec:
        if k=='O': continue
        ln=sorted(b); r.append(min(w[l] for l in ln if l<3) if k=='S' else order(f.uf(b)[1],[w[i] for i in ln])-order(f.uf(b)[0],[w[i] for i in ln]))
    return min(r,default=0)
def soft(els_,w,al):
    o=0;c=[1]+[0]*(K-1)
    for b in blocks(f,els_):
        if any(x_.kind=='IR' and b<=x_.set for x_ in els_) and not (shb(b,els_)):
            q=SB[tuple(sorted(b))]; o1,c1=pser(q['N'],q['ln'],w,al); o2,c2=pser(q['U'],q['ln'],w,al); o3,c3=pser(q['lN'],q['ln'],w,al); o4,c4=pser(q['lU'],q['ln'],w,al); m=q['m']
            for z in (c1,c2,c3,c4): assert z[0]
            o+=o1-m*o2-o3+m*o4; c=smul(c,smul(smul(c1,spow(c2,-m)),smul(sinv(c3),spow(c4,m)))); c=smul(c,smul(npow(c2,-HD),npow(c4,HD)))
    return o,c
CUT=int(os.environ.get('CUT','2'))
def tseries(F_,els_,w,seed,pre=0):      # pre: order of the prefactor; everything of TOTAL order <= CUT is kept
    tw=2*sum(w[q] for q in F_.tads)
    rr,al,_=forest.raw(F_,els_,w,seed,CUT+max(0,-pre)+abs(tw),(1,)*9)
    if rr is None: return None
    t=1
    for q in F_.tads: t=t*al[q]%P*al[q]%P
    return rr[0],[z*t%P for z in rr[1]],al
def pieces(els_,w,seed=1):
    """list of (order, series, const, (leadU,ordU))"""
    al=f.eng([0]*9,seed)[3]; lead=1; lO=0; out=[]
    for b in blocks(f,els_): o,c=pser(f.uf(b)[0],sorted(b),w,al); lead=lead*c[0]%P; lO+=o
    P_=[(k,s) for k,s in parts(els_) if ordspec(s,w)>=0]
    if not P_: return out
    so,sc=soft(els_,w,al); cI=None
    for k,spec in P_:
        if k=='lead':
            r=tseries(f,els_,w,seed,so)
            if r is None: continue
            L=[(r[0],r[1])]
        else:
            if cI is None:
                g_,q_=AB_; oU_=min(w[g_],w[q_]); pre_=so+w[g_]+2*w[q_]-2*oU_+min(-oU_,w[q_]-oU_)
                w2=[0 if i in AB_ else z for i,z in enumerate(w)]; er=tuple(eR[x_.name] for x_ in els_ if x_.name!=SEL); L_=[]
                d1={'true':0,'half':(inv(2)-cG)%P,'zero':-cG%P,'literal':0}[INS]    # wrong graph coefficient c' -> 2I+(c'-c)G
                for F_,co in ((fI,2),(fG,d1)):
                    if co:
                        r=tseries(F_,er,w2,seed,pre_)
                        if r: L_.append((r[0],[z*co%P for z in r[1]]))
                cI=L_
            g_,q_=AB_; oU,cU=pser({(1,0):1,(0,1):1},(g_,q_),w,al); oq,cq=pser({(0,1):1},(g_,q_),w,al); ox=oq-oU; xs=smul(cq,sinv(cU)); X=[0]*K
            for i in range(K-min(ox,K)): X[i+ox]=xs[i]
            li=lambda a,b_:[(a+b_*X[0])%P]+[b_*z%P for z in X[1:]]
            Up=smul(spow(cU,-2),npow(cU,-HD)); bo=w[g_]+2*w[q_]-2*oU
            fw=(bo-oU,smul(li(1,fc),smul(Up,sinv(cU)))); rh=(bo+ox,smul(smul(li(1,(DD-2)*inv(2)),smul(xs,li(2,-1))),Up)); L=[]
            for oI,sI in cI:
                for (o,s) in ((fw,rh) if k=='os' else (fw,)): L.append((oI+o,[z*(1 if k=='os' else -1)%P for z in smul(sI,s)]))
        ph0=0; ex=[1]+[0]*(K-1)
        for s in spec:
            if s[0]=='O': continue
            o,q=expo(s,w,al); assert o>=0; q=[0]*min(o,K)+q[:max(0,K-o)]; ph0=(ph0+q[0])%P; ex=smul(ex,sexp([0]+[-z%P for z in q[1:]]))
        ex=smul(ex,sc)
        for o,s in L: out.append((o+so,smul(s,ex),ph0,(lead,lO)))
    return out
def value(fo,w,seed=1,coef=None):
    grp={}; st={}; raw_=99
    for ii,t_ in enumerate(fo):
        for v,ser,key,ul in pieces(t_,w,seed):
            k_=(key,ul); g=grp.setdefault(k_,{}); st[k_]=min(st.get(k_,999),v); sg=(-1)**len(t_)*(coef or {}).get(ii,1)
            for i,z in enumerate(ser):
                if z: g[v+i]=(g.get(v+i,0)+sg*z)%P; raw_=min(raw_,v+i)
    r=[]
    for k_,g in grp.items(): top=st[k_]+K; nz=[o for o in g if g[o] and o<top]; r.append((min(nz) if nz else top,k_[1][1],bool(nz)))
    return r,raw_
fo=named(e,FO); n=len(f.L); ix={l:i for i,l in enumerate(f.L)}; names=FO.split()
def emb(Q,b):
    r={}
    for m,c in Q.items():
        v=[0]*n
        for a,l in zip(m,sorted(b)): v[ix[l]]=a
        r[tuple(v)]=c
    return r
def polys(fo):
    base=fanpolys(f,fo); specs=[]
    for q in SB.values():
        for Pn in (q['N'],q['lN']):
            r=emb(Pn,q['ln']); 
            if len(r)>1: base.append(r)
    for t in fo:
        for _,s in parts(t):
            if not any(set(s)==set(z) for z in specs): specs.append(s)
    uf=[]; one={(0,)*n:1}
    for s in specs:
        L_=[((one if k!='F' else emb(f.uf(b)[0],b)),({tuple(int(i==ix[l]) for i in range(n)):1 for l in b if l<3} if k=='S' else emb(f.uf(b)[1],b))) for k,b in s if k!='O']; U=one; F_={}
        for u_,_ in L_: U=pmul(U,u_)
        for i,(u_,g) in enumerate(L_):
            q=g
            for j,(u2,_) in enumerate(L_):
                if j!=i: q=pmul(q,u2)
            F_=padd(F_,q)
        uf.append((U,F_))
    base+=[z[1] for z in uf]
    for i in range(len(uf)):
        for j in range(i): base.append(padd(pmul(uf[i][1],uf[j][0]),pmul(uf[j][1],uf[i][0])))
    return [q for q in base if len(q)>1],specs
t0=time.time(); ps,specs=polys(fo); rs=enumrays(ps,n,CAP); nenum=len(rs)
if os.environ.get('CONE'):
    from cone import conerays,isray
    a_=set(rs)
    for sd in (1,2): a_|={w for w in conerays(ps,n,9999,sd,int(os.environ['CONE']))[0] if w not in a_ and isray(ps,w)}
    rs=sorted(a_)
tv=set()
for w in rs:
    w9=full(f.L,w)
    for s in specs: o=ordspec(s,w9); tv.add(tuple(x-o if i in f.L else 0 for i,x in enumerate(w9)))
tv.add(tuple(full(f.L,[1]*n))); tv=sorted(tv,key=lambda w:(max(w)-min(w),sum(map(abs,w)),w)); pr=lambda w:[w[i] for i in f.L]
TAG=f"f{FAMILY} kind={KIND} d={DIMD} ins={INS}{' PAwrong' if PAW else ''} cap={CAP}"; mg=lambda r:min([q[0] for q in r]+[99])
if __name__=='__main__':
    print(TAG,'rays',nenum,'+',len(rs)-nenum,'max entry',max(map(max,rs)),'vectors',len(tv),'classes',len(specs),'setup',round(time.time()-t0),'s',flush=True)
    LIM=float(os.environ.get('LIM','60'))
    if os.environ.get('CTRL'):
        base=[w for w in tv if mg(value([()],w)[0])<=0]; print(TAG,'control bare: nonpositive on',len(base),'of',len(tv),[pr(w) for w in base][:8],flush=True)
        def rep(lab,fo_,coef=None):
            b=[]; mn=99
            for w in base:
                m=mg(value(fo_,w,1,coef)[0]); mn=min(mn,m)
                if m<=0: b.append((pr(w),m))
            print(TAG,'control',lab,'min',mn,'nonpositive',len(b),b[:2],'->','FAILS' if b else 'ok',flush=True)
        rep('FULL forest',fo)
        for q in sorted({c for t in names for c in t if c!='1'}): rep('element '+q+' removed',[t for t,n_ in zip(fo,names) if q not in n_])
        for i in range(1,len(fo)):
            if len(names[i])==1: rep('coefficient of '+names[i]+' *8/7',fo,{i:8*inv(7)%P})
        sys.exit()
    CH,NCH=map(int,CHK.split('/')); mine=tv[CH::NCH]; hist={}; bad=[]; up=dn=None; k=0; arg=[None,None]; t0=time.time()
    def out(fin): print(TAG,'chunk',CHK,'DONE' if fin else 'partial',k,'of',len(mine),'min margin',min(hist,default=99),'hist',dict(sorted(hist.items())),'nonpositive',len(bad),bad[:8],'| d-4 upper',up,arg[0],'lower',None if dn is None else -dn,arg[1],'|',round(time.time()-t0),'s',flush=True)
    for w in mine:
        if time.time()-t0>LIM: break
        q,rw=value(fo,w); k+=1; b=mg(q); hist[b]=hist.get(b,0)+1
        if b<=0: bad.append((pr(w),b,rw))
        for m,o,_ in q:
            if m>0 and o>0 and (up is None or Fr(2*m,o)<up): up=Fr(2*m,o); arg[0]=(pr(w),m,o)
            if m>0 and o<0 and (dn is None or Fr(2*m,-o)<dn): dn=Fr(2*m,-o); arg[1]=(pr(w),m,o)
        if k%25==0: out(False)
    out(k==len(mine))
