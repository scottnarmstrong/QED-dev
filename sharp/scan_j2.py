"""Ray margins of j2 with soft letters. scan_j2.py 2a|2b CAP i/n ; env DIMD, CTRL=1, LIM, INS (2b)
2a: 13 forests: 1 A B P PA PB | C CA E EB | D DC DE.  C: photon 0 soft {0,3}; E: photon 1 soft {1,5}; D: labels 128[(2,1,1)+(1,2,1)+(1,1,2)]
2b: 10 forests: 1 A P PA | C CA | D DA DC DAC.  D: 128 (2,2) + 256 (3,1), DA = row 256 (1,3)x(1,1)."""
import os,sys,time
FAM,CAPJ,CHJ=sys.argv[1],int(sys.argv[2]),sys.argv[3]; os.environ['KIND']='t'; os.environ.setdefault('SK','16'); os.environ.setdefault('DIMD','987654321'); LIMJ=float(os.environ.get('LIM','1e5'))
sys.argv=['scan2.py',FAM,str(CAPJ),CHJ]; s2=open('scan2.py').read(); exec(s2[:s2.index("def value(fo,w")])
from uv import IRel
exec(_src[_a:_src.index('SB=dict(')])
TAD=2; Lfull=list(f.L); f.L=[l for l in f.L if l!=TAD]; _raw=forest.raw
def raw_(F_,*a):
    if TAD in F_.L: return _raw(F_,*a)
    q=F_.L; F_.L=sorted(q+[TAD])
    try: return _raw(F_,*a)
    finally: F_.L=q
forest.raw=raw_; f0=f; fD=None; EX=None
if FAM=='2a':
    for nm_,s_,q_ in (('C',0,3),('E',1,5)): e[nm_]=IRel(f,(s_,),(q_,)); e[nm_].name=nm_; SB[(s_,q_)]=polyd('1a',(1,2),(1,2),(s_,q_),(s_,))
    ND=[((1,1,0)+l+(0,0,0),(128,)) for l in ((2,1,1),(1,2,1),(1,1,2))]; fD=lift('2aD',ND,V,m2,nu_); fD.x='2a'; fD.L=list(f.L)
    TERMS=[(n_,'f',n_) for n_ in "1 A B P PA PB C CA E EB".split()]+[('D','fD','1'),('DC','fD','C'),('DE','fD','E')]; UV_="1 A B P PA PB".split()
else:
    keep=dict(globals()); g_={}; _a=sys.argv; import subprocess; sys.argv=['j2_letters.py',str(DIMD)]; exec(open('j2_letters.py').read().split("if __name__")[0],g_); sys.argv=_a
    iv_=lambda o:{m[0]:{k:v.v for k,v in p.items()} for m,p in o.items()}
    EX=dict(C=iv_(g_['C_X']),CA=iv_(g_['C_A']),D=iv_(g_['D_0']),DA=iv_(g_['D_row']),DC=iv_(g_['DC_0']),DAC=iv_(g_['DC_row']),x1=iv_(g_['BX']),xA=iv_(g_['BA']),DCprod=iv_(g_['DCprod']))
    import ser; SER=ser.S; ZERO=ser.ZERO; KS=ser.K; from ser import m as MON,expm,pows; outer=ser.outer
    e['C']=IRel(f,(0,),(3,)); e['C'].name='C'; TERMS=[(n_,'f',n_) for n_ in "1 A P PA".split()]+[(n_,'x',n_) for n_ in "C CA D DA DC DAC".split()]; UV_="1 A P PA".split()
els_of=lambda n_:tuple(e[c] for c in n_ if c!='1')
SGN={n_:(-1)**len(n_.replace('1','')) for n_,_,_ in TERMS}
def snpow(x,q):
    iL=inv(x.c[0]); a=[y*iL%P for y in x.c]; r=[1]+[0]*(KS-1)
    for n_ in range(1,KS): r[n_]=inv(n_)*sum((q*j-(n_-j))*a[j]*r[n_-j] for j in range(1,n_+1))%P
    return SER(0,r)
def explicit(nm_,w):
    """pieces of an explicit 2b letter in the engine's normalization (constant alpha^nu factors dropped as in the engine, tadpole kept)"""
    al=f0.eng([0]*9,1)[3]; a={l:MON(w[l],al[l]) for l in (0,1,3,4)}; V_=a[1]+a[4]; w1=V_.inv(); x1=a[4]*w1; dl=a[1]*x1; en=a[4]*x1; out=[]
    for md,p in EX[nm_].items():
        b=a[3]+dl if md=='K' else a[3]; r=(a[0]+b).inv(); y=b*r; ph=b*y+(a[1] if md=='S' else en)
        if ph.o<0: continue
        mx=lambda i:max(k[i] for k in p)+1; pw,px,pd=pows(w1,mx(0)),pows(x1,mx(1)),pows(dl,mx(6)); rp,yp=pows(r,8),pows(y,12); gr={}; v=ZERO
        for k,c in p.items(): gr.setdefault(k[4:6],[]).append((k,c))
        for ij,l in gr.items():
            t=u=ZERO
            for (n_,yy),c in outer(*ij).items(): t=t+(rp[n_]*yp[yy]).scale(c)
            for k,c in l: u=u+(pw[k[0]]*px[k[1]]*pd[k[6]]).scale(c)
            v=v+u*t
        ui=r*w1; v=v*rp[2]*w1*w1*snpow(ui,HD); c0=ph.c[0] if ph.o==0 else 0; v=v*expm(SER(0,[0]+ph.c[1:]) if ph.o==0 else ph)
        if v.o>10**5: continue
        mw=w[0]+w[1]+3*w[3]+2*w[4]; out.append((v.o+mw,[z*NORM%P for z in v.c],c0,(inv(ui.c[0]),-ui.o)))
    return out
NORM=1
def term(nm_,src,els_,w):
    global f
    if src=='x': return explicit(nm_,w)
    f=fD if src=='fD' else f0
    try: return pieces(els_of(els_),w)
    finally: f=f0
def margin(w,drop=(),coef={},repl={}):
    grp={}; st={}; tm={}
    for nm_,src,els_ in TERMS:
        if nm_ in drop: continue
        pc=term(nm_,src,els_,w) if nm_ not in repl else [(o,[z*c%P for z in s_],k_,u_) for rn,c in repl[nm_] for o,s_,k_,u_ in (explicit(rn,w) if src=='x' else term(rn,src,els_,w))]
        for v,s_,key,ul in pc:
            k_=(key,ul); g=grp.setdefault(k_,{}); tp=v+len(s_); st[k_]=min(st.get(k_,999),tp); sg=SGN[nm_]*coef.get(nm_,1)
            nz=[v+i for i,z in enumerate(s_) if z]
            if nz: tm.setdefault(k_,[]).append((nm_,nz[0]))
            for i,z in enumerate(s_):
                if z: g[v+i]=(g.get(v+i,0)+sg*z)%P
    r=[]
    for k_,g in grp.items(): nz=[o for o in g if g[o] and o<st[k_]]; r.append((min(nz) if nz else st[k_],k_[1][1],bool(nz),tm.get(k_)))
    return r
# normalization of the explicit letters: bare graph, one generic vector; then tested on every vector
if FAM=='2b':
    w0=[0]*9; pe=pieces((),w0)[0]; px_=explicit('x1',w0)[0]; assert pe[0]==px_[0] and pe[2]==px_[2],(pe,px_); NORM=pe[1][0]*inv(px_[1][0])%P; LN=pe[3][0]*inv(px_[3][0])%P; _ex=explicit
    explicit=lambda n_,w:[(o,s_,k_,(u_[0]*LN%P,u_[1])) for o,s_,k_,u_ in _ex(n_,w)]
def group(pcs):
    g={}
    for v,s_,k_,u_ in pcs:
        for i,z in enumerate(s_):
            if z and v+i<=CUT: q=g.setdefault((k_,u_),{}); q[v+i]=(q.get(v+i,0)+z)%P
    return {k_:{o:z for o,z in q.items() if z} for k_,q in g.items() if any(q.values())}
fo=[els_of(x_) for x_ in ("1 A B P PA PB C CA E EB" if FAM=='2a' else "1 A P PA C CA").split()]; n=len(f.L); ix={l:i for i,l in enumerate(f.L)}
i0=s2.index("def emb(Q,b)"); i1=s2.index("t0=time.time(); ps,specs"); exec(s2[i0:i1])
t0=time.time(); ps,specs=polys(fo); rs=enumrays(ps,n,CAPJ); tv={tuple(1 if i in f.L else 0 for i in range(9))}
for w in rs:
    w9=full(f.L,w)
    for s_ in specs: o=ordspec(s_,w9); tv.add(tuple(x-o if i in f.L else 0 for i,x in enumerate(w9)))
tv=sorted(tv,key=lambda w:(max(w)-min(w),sum(map(abs,w)),w)); pr=lambda w:[w[i] for i in f.L]; mn=lambda r:min([q[0] for q in r]+[99])
TAG=f"F1 f{FAM} d={DIMD} ins={INS} cap={CAPJ}"
if __name__=='__main__':
    print(TAG,'lines',f.L,'forests',len(TERMS),'rays',len(rs),'max entry',max(map(max,rs)),'vectors',len(tv),'setup',round(time.time()-t0),'s',flush=True)
    if os.environ.get('CTRL'):
        def rep(lab,vs=tv,**k):
            bad=[(pr(w),mn(margin(w,**k))) for w in vs]; bad=[b for b in bad if b[1]<=0]; print(TAG,'control',lab,'nonpositive',len(bad),bad[:4],'->','FAILS' if bad else 'PASSES',flush=True)
        alln=[t[0] for t in TERMS]; rep('full'); rep('bare',drop=alln[1:]); rep('UV letters only',drop=[x_ for x_ in alln if x_ not in UV_])
        for c in sorted({c for t in alln for c in t if c!='1'}): rep('letter '+c+' removed',drop=[t for t in alln if c in t])
        for t in alln[1:]: rep('coefficient of '+t+' *8/7',coef={t:8*inv(7)%P})
        ns=[t for t in alln if t in('DC','DE','DAC')]; rep('nested terms removed',drop=ns)
        for t in ns: rep('nested '+t+' alone removed',drop=[t])
        if FAM=='2b': rep('C one-soft without its mass row: CA removed',drop=['CA']); rep('D without its row (DA, DAC removed)',drop=['DA','DAC']); rep('S2 = L alone = nested term replaced by the product of the two coefficients',drop=['DAC'],repl={'DC':[('DCprod',1)]})
        sys.exit()
    c_,nc=map(int,CHJ.split('/')); mine=tv[c_::nc]; hist={}; bad=[]; up=dn=None; k=0; mism=0; t0=time.time()
    for w in mine:
        if time.time()-t0>LIMJ: break
        r=margin(w); k+=1; b=min(mn(r),99); hist[b]=hist.get(b,0)+1
        if b<=0: bad.append((pr(w),b,[q for q in r if q[0]<=0]))
        for m_,o,_,_ in r:
            if 0<m_<99 and o>0: up=min(up or Fr(99),Fr(2*m_,o))
            if 0<m_<99 and o<0: dn=min(dn or Fr(99),Fr(2*m_,-o))
        if FAM=='2b': mism+=sum(group(pieces(els_of(a_),w))!=group(explicit(b_,w)) for a_,b_ in (('1','x1'),('A','xA')))
    print(TAG,'chunk',CHJ,'DONE' if k==len(mine) else 'PARTIAL',k,'of',len(mine),'min margin',min(hist),'hist',dict(sorted(hist.items())),'nonpositive',len(bad),bad[:6],'d-4 in',f'(-{dn},{up})','' if FAM=='2a' else f'engine/explicit mismatches for 1, A (orders<=2): {mism}',round(time.time()-t0),'s',flush=True)
