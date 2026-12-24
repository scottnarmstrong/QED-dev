"""Ray margins of the subtracted three-loop families with the 'sharp' UV damping exp(-sum photon alpha) in every UV block
(one-loop SE blocks: on-shell mass row with exp(-Phi_A), the w row with the sharp damping). Uses the study's order engine; the
treatment of exponents is new.   usage: sharp_margins.py FAMILY CAP MODE(sharp|phi) i/n SECONDS   (DIMD env for d)"""
import os as _o; [_o.environ.setdefault(k,'1') for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS')]
import sys,os,io,contextlib
ROOT=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..')); S=os.path.abspath(os.environ['STUDY_RESIDUAL']); sys.path.insert(0,S); os.chdir(S); os.environ.setdefault('QED_ROOT',ROOT)
FAM_,CAP_,MODE,CHK,LIMS=sys.argv[1],int(sys.argv[2]),sys.argv[3],sys.argv[4],float(sys.argv[5]); os.environ.setdefault('DIMD','4')
SOFTF=FAM_ in ('b','g','i','j') and not os.environ.get('LAM')
if SOFTF:
    src=open('nsmd.py').read().split("import time\nLIM=")[0]
    sys.argv=['x',FAM_,str(CAP_),'os','0/1']; exec(src)
else:
    sys.argv=['x']; import forest; from run2 import *
    DIMD=int(os.environ['DIMD']); damp=lambda f,e,w,al,k:(0,[1]+[0]*(K-1))
    FO={'h':'1 A B AB','j':'1 P A PA','i':'1 P A B PA PB','g':'1 P Q A PA QA','b':'1 P B A PA BA','a':"1 P Q A B AB PA QB",'2b':'1 P A PA','2a':'1 P A B PA PB','c':"1 P Q",'d':"1 P Q A PA QA"}[FAM_ if FAM_[0]!='2' else FAM_[:2]]
import time,itertools,random
FO=os.environ.get("FOX",FO)
LAM=bool(os.environ.get('LAM')); FULLM=bool(os.environ.get('FULLM'))   # LAM: common factor exp(-lam^2 sum a), lam>0 ; FULLM: sharp mass (no on-shell row)
from forest import *
import forest
damp=forest.damp if SOFTF else damp
DD=DIMD%P
def options(f,els):
    """list of (os choice dict, exponent spec) ; exponent spec = list of (kind, block)"""
    os_=[e for e in els if getattr(e,'os',None)]; uv=[e for e in els if e.kind=='UV']; out=[]
    for ch in itertools.product('NM',repeat=len(os_)):
        c=dict(zip([id(e) for e in os_],ch)); spec=[]
        for b in blocks(f,els):
            inn=[e for e in uv if b<=e.set]; e=min(inn,key=lambda z:len(z.set)) if inn else None
            sharp=MODE=='sharp' and e is not None and not(id(e) in c and c[id(e)]=='M')
            spec.append(('S' if sharp else 'F',b))
        out.append((ch,spec))
    return os_,out
def expo(f,s,w,al):
    k,b=s; ln=sorted(b)
    if k=='S':
        Q={tuple(int(i==j) for i in range(len(ln))):1 for j,l in enumerate(ln) if l<3}; return pser(Q,ln,w,al)
    U,Fp=f.uf(b); ou,cu=pser(U,ln,w,al); of,cf=pser(Fp,ln,w,al); return of-ou,smul(cf,sinv(cu))
def ordspec(f,spec,w):
    r=[]
    for k,b in spec:
        ln=sorted(b)
        r.append(min(w[l] for l in ln if l<3) if k=='S' else order(f.uf(b)[1],[w[i] for i in ln])-order(f.uf(b)[0],[w[i] for i in ln]))
    return min(r)
def shift(X,o,c):
    for i in range(K-min(o,K)): X[i+o]=(X[i+o]+c[i])%P
def term2(f,els,os_,ch,spec,w,seed):
    al=f.eng([0]*9,seed)[3]; lead=1
    for b in blocks(f,els):
        o,c=pser(f.uf(b)[0],sorted(b),w,al); lead=lead*c[0]%P
    parts=[(0,[1]+[0]*(K-1))]; w2=list(w)
    for e,cc in zip(os_,ch):
        g_,q_=e.os; w2[g_]=w2[q_]=0; oU,cU=pser({(1,0):1,(0,1):1},(g_,q_),w,al); oq,cq=pser({(0,1):1},(g_,q_),w,al)
        ox=oq-oU; X=[0]*K; shift(X,ox,smul(cq,sinv(cU))); lin=lambda a,b:[(a+b*X[0])%P]+[b*z%P for z in X[1:]]
        base=w[g_]+2*w[q_]
        if cc=='N': new=[(base-3*oU,smul(lin(-2,3),spow(cU,-3)))]
        else:
            xs=smul(cq,sinv(cU))
            new=[(base-3*oU,smul(lin(1,(DD*DD-4)*inv(4)),spow(cU,-3))),(base+ox-2*oU,smul(smul(lin(1,(DD-2)*inv(2)),smul(xs,lin(2,-1))),spow(cU,-2)))]
        parts=[(a+o,smul(c,s)) for a,c in parts for o,s in new]
    pmin=min(o for o,_ in parts); tot={}; hi=99
    for sel in itertools.product((0,1),repeat=len(os_)):
        mu=[1]*9; fac=1
        for e,cc,s in zip(os_,ch,sel):
            g_,q_=e.os; xs=[m*al[q_]*inv(al[g_]+m*al[q_])%P for m in (2,3)]; U3=[pow(al[g_]+m*al[q_],3,P) for m in (2,3)]
            A=[(1+(DD*DD-4)*inv(4)*z)%P for z in xs]; B=[(3*z-2)%P for z in xs]; dt=(A[0]*B[1]-A[1]*B[0])%P
            v=(B[1]*U3[0] if s==0 else -B[0]*U3[1]) if cc=='M' else (-A[1]*U3[0] if s==0 else A[0]*U3[1])
            fac=fac*v*inv(dt)%P; mu[q_]=(2,3)[s]
        rr,_,_=raw(f,els,w2,seed,2+max(0,-pmin),mu)
        if rr is None: continue
        for o,c in parts: acc(tot,rr[0]+o,[z*fac%P for z in smul(rr[1],c)])
        hi=min(hi,rr[0]+pmin+K-1)
    if not tot: return None
    o0=min(tot); ser=[tot.get(o0+i,0) if o0+i<=hi else 0 for i in range(K)]; ph0=0
    for s in spec:
        o,q=expo(f,s,w,al); assert o>=0
        q=[0]*min(o,K)+q[:max(0,K-o)]; ph0=(ph0+q[0])%P; ser=smul(ser,sexp([0]+[-z%P for z in q[1:]]))
    o,q=damp(f,els,w,al,4); return o0+o,smul(ser,q),ph0,lead
def value2(f,fo,w,seed=1):
    grp={}; raw_=99
    for els in fo:
        os_,ops=options(f,els)
        for ch,spec in ops:
            if ordspec(f,spec,w)<0: continue
            t=term2(f,els,os_,ch,spec,w,seed)
            if t is None: continue
            v,ser,key,ul=t; g=grp.setdefault((key,ul),{})
            for i,z in enumerate(ser):
                if z: g[v+i]=(g.get(v+i,0)+(-1)**len(els)*z)%P; raw_=min(raw_,v+i)
    return min([min(o for o in g if g[o]) for g in grp.values() if any(g.values())],default=99),raw_
if FAM_[0]=='2':
    src=open('low_m2.py').read().split("c,k=sys.argv[1]")[0]; exec(src); f=F2x(FAM_[1],FAM_[2]); f.x=FAM_; U_=dict(b=dict(A=(1,4),P=(0,1,3,4)),a=dict(A=(1,4,5),B=(0,3,4),P=(0,1,3,4,5)))[FAM_[1]]
    e={k:UVel(f,v) for k,v in U_.items()}
elif SOFTF: f=Fam(FAM_,DIMD); e=els(f)
else: f=Fam(FAM_,DIMD); e=els(f)
from run2 import OS
for k_ in ('' if FULLM else OS.get(FAM_,'')): e[k_].os=tuple(sorted(e[k_].set))
fo=named(e,FO); t0=time.time(); n=len(f.L); ix={l:i for i,l in enumerate(f.L)}
def emb(Q,b):
    r={}
    for m,c in Q.items():
        v=[0]*n
        for a,l in zip(m,sorted(b)): v[ix[l]]=a
        r[tuple(v)]=c
    return r
base=(fanpolys2 if SOFTF else fanpolys)(f,fo); specs=[]
for els_ in fo:
    for ch,sp_ in options(f,els_)[1]:
        if not any(set(sp_)==set(q) for q in specs): specs.append(sp_)
def UFs(spec):
    U={(0,)*n:1}; F_={}
    L_=[(({(0,)*n:1}) if k=='S' else emb(f.uf(b)[0],b),{tuple(int(i==ix[l]) for i in range(n)):1 for l in b if l<3} if k=='S' else emb(f.uf(b)[1],b)) for k,b in spec]
    for u_,_ in L_: U=pmul(U,u_)
    for i,(u_,g) in enumerate(L_):
        q=g
        for j,(u2,_) in enumerate(L_):
            if j!=i: q=pmul(q,u2)
        F_=padd(F_,q)
    return U,F_
if MODE=='sharp':
    uf=[UFs(s) for s in specs]; base+=[z[1] for z in uf]
    for i in range(len(uf)):
        for j in range(i): base.append(padd(pmul(uf[i][1],uf[j][0]),pmul(uf[j][1],uf[i][0])))
    if LAM:
        ph={tuple(int(i==ix[l]) for i in range(n)):1 for l in range(3)}; base.append(ph); base+=[padd(z[1],pmul(z[0],ph)) for z in uf]
    base=[q for q in base if len(q)>1]
rs=enumrays(base,n,CAP_); tv=set()
for w in rs:
    w9=full(f.L,w)
    for s in specs: 
        o=ordspec(f,s,w9)
        if LAM: o=min(o,min(w9[l] for l in range(3)))
        tv.add(tuple(x-o if i in f.L else 0 for i,x in enumerate(w9)))
tv.add(tuple(full(f.L,[1]*n))); tv=sorted(tv,key=lambda w:(max(w)-min(w),sum(map(abs,w)),w))
i_,n_=map(int,CHK.split('/')); mine=tv[i_::n_]; print(FAM_,MODE,'d',DIMD,'rays',len(rs),'vectors',len(tv),'chunk',len(mine),'exponent classes',len(specs),round(time.time()-t0),'s',flush=True)
mn=99; bad=[]; hist={}; k=0; t0=time.time()
for w in mine:
    if time.time()-t0>LIMS: break
    b,r=value2(f,fo,w); k+=1; mn=min(mn,b); hist[b]=hist.get(b,0)+1
    if b<=0: bad.append(([w[i] for i in f.L],b,r))
print('done',k,'of',len(mine),'min margin',mn,'hist',dict(sorted(hist.items())),'nonpositive',len(bad),bad[:12],round(time.time()-t0),'s',flush=True)
