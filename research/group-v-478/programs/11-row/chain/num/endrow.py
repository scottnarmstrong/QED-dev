"""endrow.py THREADS SUB PT EC P ROWFILE ZKEY X0 R Q PBITS K OUT: the leg at a singular end with exact lowest coefficients. x = local variable (1: t; 0+: z; 0-: -z; inft: 1/t), on the leg x = (R/Q) y, 0 <= y <= 1, logarithms of y.
EC: exact solutions of the adjoint system and class with poles up to P; EV = values of all solutions at X0 (endgen.py with the same logarithm). -> row/trial/end_OUT.pkl"""
from cfg import *
import sys,pickle,json,time,math,os; sys.path[:0]=['src','row']; from nphead import *; from blk import sub_; from fractions import Fraction as Fr; from flint import fmpz_mat,fmpz,arb,arb_mat; from multiprocessing import get_context
t0=time.time(); nt=int(sys.argv[1]); sub,PT,EC,PP_,RF,ZK,X0,R,Q,PB,K,OUT=sys.argv[2:14]; R,Q,PB,K=int(R),int(Q),int(PB),int(K); WP=int(os.environ.get('WP','640')); ctx.prec=WP; say=lambda *a:print(*a,'%.0f s'%(time.time()-t0),flush=True)
D=pickle.load(open(EC,'rb')); ix=D['ix']; n=len(ix); SOL=D['A'] if isinstance(D['A'],list) else D['A']['keep']; RES=D['res'][int(PP_)] if 'res' in D else None
far=PT=='inft'; rho=Fr(R,Q)                       # x = rho y
val=[]; EV=pickle.load(open(EC.replace('.pkl','_all_%s_%d_%d.pkl'%(X0,R,Q)),'rb')); cols=[]
for sp,w,v in EV: v=[arb(a) for a in v]; cols+=[[v[i*w+j] for i in range(n)] for j in range(w)]
row=pickle.load(open(RF,'rb')); lam=[arb(a) for a in (row[float(ZK)] if ZK not in ('mu','lam') else row[ZK])]
if len(lam)==NALL and n!=NALL: lam=[lam[i] for i in ix]
if ZK=='mu' or sub==NA:                                              # the constant row of the tadpole is added for z < 0
    v0=arb(pickle.load(open(os.environ['ROW0'],'rb'))['v']); lam[ix.index(TAD)]+=v0
sc=[1/max(abs(a) for a in c).mid() for c in cols]; Phi=arb_mat(n,n,[(cols[j][i]*sc[j]).mid() for i in range(n) for j in range(n)]); c=Phi.solve(arb_mat(n,1,[a.mid() for a in lam])); cf=[(c[j,0]*sc[j]).mid() for j in range(n)]; rs=max(abs(float(sum((Phi[i,j]*c[j,0] for j in range(n)),arb(0))-lam[i])) for i in range(n)); say('all solutions: residual %.1e, radius of the coefficients %.1e'%(rs,max(abs(float(a)) for a in cf)))
# coordinates in the class
off=0; cls=[]
for sg,g,P,KS in SOL:
    if RES is None: H=fmpq_mat(P,P,[int(i==j) for i in range(P) for j in range(P)]); part=None
    else: H=mat(RES[sg]['hom']); part=mat(RES[sg]['part'])
    if part is not None and any(a!=0 for a in part.entries()): H=fmpq_mat(P,H.ncols()+1,[(H[i,j] if j<H.ncols() else part[i,0]) for i in range(P) for j in range(H.ncols()+1)]); haspart=True
    else: haspart=False
    w=H.ncols(); cc=cf[off:off+P]; off+=P
    if w==0: say('class',sg,'empty; coefficients there at most %.1e'%max(abs(float(a)) for a in cc)); continue
    # pivots of the columns
    Rr,rk=H.transpose().rref(); piv=[next(j for j in range(P) if Rr[i,j]!=0) for i in range(rk)]; assert rk==w
    B=Rr.transpose(); d=[cc[p] for p in piv]; lo=max(abs(float(sum((arb(int(B[i,j].p))/int(B[i,j].q)*d[j] for j in range(w) if B[i,j]!=0),arb(0))-cc[i])) for i in range(P)); s_=max(abs(float(a)) for a in cc)
    pc=None
    if haspart: # coefficient of the particular solution
        X_=H.transpose(); A_=fmpq_mat(w,w,[H[p,j] for p in piv for j in range(w)]).inv(); pc=sum((arb(int(A_[w-1,i].p))/int(A_[w-1,i].q)*d[i] for i in range(w)),arb(0))
    say('class',sg,'dimension',w,'of',P,'distance from the class %.1e, size %.1e'%(lo,s_),'coefficient of the target' if haspart else '',pc.str(30,radius=False) if haspart else ''); cls.append((sg,g,B,d,KS))
pickle.dump(dict(cls=[(sg,S(B),[a.str(150,radius=False) for a in d]) for sg,g,B,d,KS in cls],ix=ix),open('row/trial/cls_%s.pkl'%OUT,'wb'))
# ---- the system in the variable of the leg: e_j, m_ij of the t system as power series in x (orders from val)
TS=json.load(open('row/trial/sys_%s.json'%sub)); assert TS['ix']==ix
def tox(cs):
    """polynomial in t -> (valuation, coefficients) in x"""
    p=fmpq_poly([fmpq(Fr(a).numerator,Fr(a).denominator) for a in cs])
    if PT in ('0+','0-'): p=p(fmpq_poly([1,-1 if PT=='0+' else 1]))
    if far: d=p.degree(); return -d,[p[d-k] for k in range(d+1)]
    v=low(p); return v,[p[k] for k in range(v,p.degree()+1)]
Es=[tox(q['e'][0]) for q in TS['cols']]; vr=[e[0] for e in Es]; SC=set(TS.get('scale',[]))                       # smallest valuation of the entries with the multiplier j
for q in TS['cols']:
    for i,p in q['ent']:
        if any(int(a) for a in p[0]): vr[i]=min(vr[i],tox(p[0])[0]+(1 if not far else -1))
Es=[tox([0]+[int(a) for a in q['e'][0]]) if j in SC else e for j,(q,e) in enumerate(zip(TS['cols'],Es))]   # t H_i is stored: multiplier = row / (t e)
HI=[(p,{int(i):tox(a) for i,a in al.items()}) for p,al in TS['hist']]
qf=lambda a:(arb(int(a.p))/int(a.q)); O=Local(adjoint(place(sub_(ix),PT)[0]),n,place({},PT)[1]); say('local system ready, saturated blocks',O.nsat)
TI={}
for (i,j),r in O.Tinv.items(): o=order(r); lo=low(r[0]); assert len([1 for t in range(r[1].degree()+1) if r[1][t]!=0])==1; TI[i,j]=(o,[r[0][t]/r[1][r[1].degree()] for t in range(lo,r[0].degree()+1)])
def tomu(Lam,zero,conv):
    """Lam[i] = {(k,l): value}: change of functions and division by e_j; values up to the smallest known order"""
    for p,al in HI:
        for i,(v,cs) in al.items():
            for (k,l),y in list(Lam[i].items()):
                for t,a in enumerate(cs):
                    if a!=0: Lam[p][k+v+t,l]=Lam[p].get((k+v+t,l),zero)+y*conv(a)
    return Lam
def div(Lj,e,kmax,zero,conv):
    v,cs=e; out={}; cs=[conv(a) for a in cs]; iv=1/cs[0]
    for l in {l for _,l in Lj}:
        ks=[k for k,m in Lj if m==l]; a=min(ks); q=[]
        for k in range(a,kmax+v+1):
            x=Lj.get((k,l),zero)
            for t in range(1,min(len(cs)-1,k-a)+1): x=x-cs[t]*q[k-a-t]
            q.append(x*iv)
        for t,x in enumerate(q): out[a+t-v,l]=x
    return out
sys.path[:0]=[((os.getenv('QED_WORK') or os.getcwd()) + '/plans/ivm/rowleg')]; import rowleg as rl; rl.OFF=1; IS=dict(N=n,K=1,o=[0]*n,cols=[dict(e=[[int(a) for a in q['e'][0]]],ent=[[i,[[int(a) for a in p[0]]]] for i,p in q['ent']]) for q in TS['cols']])
Ag=0; qx=[0]*n; ax=[0]*n
if far:
    B1_=[l.split() for l in open('w/B1.ix')]; kH=[-{'0':0,'C':1,'Q':2}[B1_[i][4]] for i in ix]      # |F| <= B t^p, p = 0; 1 with a numerator v.w (kind C); 2 with its square (kind Q); any other kind stops here
    for p,al in TS['hist']:
        for i,a in al.items(): kH[int(i)]=min(kH[int(i)],kH[p]-len(a)+1)
    Ag=max(kH); ax=[Ag-k for k in kH]; qx=rl.min_q(IS,ax); say('last leg: exponents A',Ag,'a',ax and (min(ax),max(ax)),'q up to',max(qx))
rq=fmpq(rho.numerator,rho.denominator); blocks=[]
for sg,g,B,d,KS in cls:
    w=B.ncols(); half=sg[0]*2//sg[1]
    # exact heads: rows (i,k,l) -> vector over the class
    HB={}
    for m,xs in g.items():
        for l,x in enumerate(xs):
            y=mat(x)*B
            for j in range(n):
                r={a:y[j,a] for a in range(w) if y[j,a]!=0}
                if r: HB[j,m,l]=r
    LF=6; LM=LF-(max(len(a) for _,al in TS['hist'] for a in al.values())-1 if far else 0); La=[{} for _ in range(n)]
    def addto(D,k,r,f):
        t=D.setdefault(k,{})
        for a,b in r.items(): t[a]=t.get(a,0)+b*f
    byj={}
    for (j,m,l),r in HB.items(): byj.setdefault(j,[]).append((m,l,r))
    for (i,j),(o,cs) in TI.items():
        for m,l,r in byj.get(j,[]):
            for t,a in enumerate(cs):
                if a!=0 and m+o+t<=LF: addto(La[i],(m+o+t,l),r,a)
    for p,al in HI:
        for i,(v,cs) in al.items():
            for (k,l),r in list(La[i].items()):
                for t,a in enumerate(cs):
                    if a!=0 and k+v+t<=LM: addto(La[p],(k+v+t,l),r,a)
    La=[{k:r for k,r in ((k,{a:b for a,b in r.items() if b!=0}) for k,r in q.items()) if r} for q in La]
    lead=[min([k for k,l in q] or [99]) for q in La]; J=max([l for q in La for k,l in q] or [0])+1; a0=max([Es[j][0]-lead[j]+qx[j] for j in range(n) if lead[j]<99]+[0]); a0=max(a0,0)
    # multipliers up to order 1 (index a0+1), as vectors
    need=max((a0+1-Ag if far else min(max(a0+1-vr[j],a0-Es[j][0]),a0+1))-a0+Es[j][0]+qx[j] for j in range(n) if lead[j]<99); say('order of the row needed exactly',need,'known up to',LM,'with exact solutions up to',KS)
    rows=[]; key=[]
    for j in range(n):
        v,cs=Es[j]; nmax=a0+1-Ag if far else min(max(a0+1-vr[j],a0-v),a0+1)
        for l in range(J):
            q=[]; a=lead[j]
            if a==99: break
            for k in range(a,min(nmax-a0+v+qx[j],LM)+1):
                x=dict(La[j].get((k,l),{}))
                for t in range(1,min(len(cs)-1,k-a)+1):
                    for b,z in q[k-a-t].items(): x[b]=x.get(b,0)-cs[t]*z
                x={b:z/cs[0] for b,z in x.items() if z!=0}; q.append(x)
                rows.append({b:z*rq**(k-v-qx[j]) if k>=v+qx[j] else z/rq**(v+qx[j]-k) for b,z in x.items()}); key.append((j,k-v+a0-qx[j],l))
    den=1
    for r in rows:
        for z in r.values(): den=math.lcm(den,int(z.q))
    say('class',sg,'pole a0',a0,'logs up to',J-1,'exact coefficients',len(rows),'common denominator %d bits'%den.bit_length(),'largest numerator %d bits'%max(int(z.p).bit_length() for r in rows for z in r.values())); blocks.append(dict(sg=sg,a0=a0,J=J,rows=rows,key=key,den=den,w=w,lead=lead))
    if 'ONLYLOW' in os.environ: continue
    # a common denominator for each coordinate of the class: coordinates which are multiples of it / 2^P make the exact coefficients integers / 2^P
    da=[1]*w; na=[0]*w
    for r in rows:
        for b,z in r.items(): da[b]=math.lcm(da[b],int(z.q))
    for r in rows:
        for b,z in r.items(): na[b]=max(na[b],abs(int(z.p)*(da[b]//int(z.q))).bit_length())
    dd=sorted((x.bit_length(),y) for x,y in zip(da,na)); say('denominators of the coordinates, bits (with the entries that follow): median',dd[w//2],'largest',dd[-3:]); blocks[-1]['da']=da
    if os.environ.get('LATTICE','0')=='0': continue
    # lattice of the rows
    dv=[1]*w; ch=[]; seen=set(); Hn=None
    ints=[tuple(sorted((b,int(z.p)*(den//int(z.q))) for b,z in r.items())) for r in rows]
    un=[r for r in dict.fromkeys(ints) if r]; un.sort(key=lambda r:(len(r),sum(abs(x) for _,x in r)))
    for a in range(0,len(un),2*w):
        part_=un[a:a+2*w]; M=fmpz_mat((Hn.nrows() if Hn else 0)+len(part_),w); o=0
        if Hn:
            for i in range(Hn.nrows()):
                for j in range(w): M[i,j]=Hn[i,j]
            o=Hn.nrows()
        for i,r in enumerate(part_):
            for b,x in r: M[o+i,b]=x
        M=M.hnf(); rk=M.rank(); Hn=fmpz_mat(rk,w,[M[i,j] for i in range(rk) for j in range(w)])
    say('lattice: rank',Hn.nrows(),'of',w,'largest entry %d bits'%max(abs(int(x)).bit_length() for x in Hn.entries())); blocks[-1]['Hn']=Hn; blocks[-1]['ints']=ints
    M=Hn.lll(); say('reduced: largest entry %d bits'%max(abs(int(x)).bit_length() for x in M.entries())); blocks[-1]['Hr']=M
# ---- the numerical series
if 'ONLYLOW' in os.environ: sys.exit()
NM=int(os.environ.get('NM','2')); KB=K+16; import random; random.seed(7); sgn=-1 if PT=='0+' else 1
aq=lambda a:arb(int(a.p))/int(a.q); I_=[(k,[(i,j,aq(M[i,j])) for i in range(n) for j in range(n) if M[i,j]!=0]) for k,M in enumerate(O.N)]; Dn=[aq(a) for a in O.D]; R0=arb_mat(n,n,[aq(a) for a in O.R0.entries()]); Id=arb_mat(n,n,[int(i==j) for i in range(n) for j in range(n)]); NZ=[(k,arb_mat(n,n,[aq(a) for a in M.entries()])) for k,M in enumerate(O.N) if k and any(a!=0 for a in M.entries())]
def inv(a):
    ctx.prec=WP; m,sp,sq=a; M=(Id*(arb(m)+arb(sp)/sq)-R0).inv(); return [tuple(int(z) for z in y.mid().man_exp()) for y in M.entries()]
mids=lambda M:arb_mat(M.nrows(),M.ncols(),[y.mid() for y in M.entries()])
blocks_out=[]
for (sg,g,B,d,KS),bl in zip(cls,blocks):
    w=B.ncols(); Bn=arb_mat(P_:=B.nrows(),w,[aq(a) for a in B.entries()]); mag=[max(abs(x),arb(1)).mid() for x in d]; V=arb_mat(w,1+NM,[(d[a].mid() if c==0 else mag[a]*random.randrange(-2**30,2**30)/2**30) for a in range(w) for c in range(1+NM)]); C0=(Bn*V); G={m:[mids(mat(x)*C0 if x[0] else None) if 0 else mids(arb_mat(n,P_,[aq(a) for a in mat(x).entries()])*C0) for x in xs] for m,xs in g.items()}
    sgr=arb(sg[0])/sg[1]; mt=KB+8+(max(Es[j][0]+qx[j] for j in range(n)) if far else 6)-min(o for o,_ in TI.values()); J=max(len(x) for x in G.values()); lo=min(G); win=max(len(O.N),len(O.D))
    ms=[m for m in range(lo,mt+1) if m not in G and m>KS]
    with get_context('fork').Pool(nt) as pool:
        for m,L_ in zip(ms,pool.imap(inv,[(m,)+tuple(sg) for m in ms])):
            iv=arb_mat(n,n,[arb(a)*arb(2)**b if a else arb(0) for a,b in L_]); r=[arb_mat(n,1+NM) for _ in range(J)]
            for k,M in NZ:
                if m-k in G:
                    for l,x in enumerate(G[m-k]): r[l]+=M*x
            for k in range(1,len(Dn)):
                if m-k in G and O.D[k]!=0:
                    for l,x in enumerate(G[m-k]):
                        r[l]-=x*(Dn[k]*(arb(m-k)+sgr))
                        if l+1<len(G[m-k]): r[l]-=G[m-k][l+1]*(Dn[k]*(l+1))
            up=arb_mat(n,1+NM); out=[None]*J
            for l in range(J-1,-1,-1): up=mids(iv*(mids(r[l])-up*(l+1))); out[l]=up
            G[m]=out
    say('series up to order',mt)
    MU=[]
    for c in range(1+NM):
        La=[{} for _ in range(n)]
        for (i,j),(o,cs) in TI.items():
            for t,a in enumerate(cs):
                if a!=0:
                    a=aq(a)
                    for m,xs in G.items():
                        for l,x in enumerate(xs): La[i][m+o+t,l]=La[i].get((m+o+t,l),arb(0))+a*x[j,c]
        for D_ in La:
            for q in D_: D_[q]=D_[q].mid()
        La=tomu(La,arb(0),aq); mu=[]
        for j in range(n):
            D_={(k,l):x for (k,l),x in La[j].items() if l<bl['J'] and k>=bl['lead'][j]}; q=div(D_,Es[j],KB-bl['a0']+qx[j],arb(0),aq) if D_ and bl['lead'][j]<99 else {}; hf=arb(rho.numerator)/rho.denominator; pw_={}
            mu.append({(k-qx[j]+bl['a0'],l):(x*hf**(k-qx[j])*(hf.sqrt() if bl['sg'][0]*2//bl['sg'][1] else 1)*(sgn**((k-qx[j])%2))).mid() for (k,l),x in q.items() if 0<=k-qx[j]+bl['a0']<=KB})
        MU.append(mu)
    # remove the unstable directions
    rws=[]
    for j in range(n):
        for nn_ in range(KB-10,KB+1):
            for l in range(bl['J']):
                q=[MU[c][j].get((nn_,l),arb(0)) for c in range(1+NM)]
                if any(a!=0 for a in q): rws.append(q)
    big0=max([abs(float(r[0])) for r in rws]+[0]); dl=[arb(0)]*NM
    if NM and rws:
        N2=arb_mat(NM,NM,[sum((r[1+a]*r[1+b] for r in rws),arb(0)) for a in range(NM) for b in range(NM)]); b2=arb_mat(NM,1,[-sum((r[1+a]*r[0] for r in rws),arb(0)) for a in range(NM)]); x2=N2.mid().solve(b2.mid()); dl=[x2[a,0].mid() for a in range(NM)]
    X_=lambda j,q:(MU[0][j].get(q,arb(0))+sum((dl[a]*MU[1+a][j].get(q,arb(0)) for a in range(NM)),arb(0)))
    after=max([abs(float(X_(j,(m,l)))) for j in range(n) for m in range(KB-10,KB+1) for l in range(bl['J'])]); say('last coefficients %.1e, trial solutions times'%big0,['%.1e'%float(a) for a in dl],'afterwards %.1e'%after)
    # exact lowest coefficients
    dn=[d[a]+sum((dl[c]*V[a,1+c] for c in range(NM)),arb(0)) for a in range(w)]; fac=(arb(rho.numerator)/rho.denominator).sqrt() if sg[0]*2//sg[1] else arb(1)
    u=[[[0]*(K+1) for _ in range(bl['J'])] for _ in range(n)]; wd=0; tmax=0; vi=[int((dn[a]*fac/bl['da'][a]*arb(2)**PB+arb(0.5)).mid().floor().unique_fmpz()) for a in range(w)]
    for j in range(n):
        for (m,l),x in list(MU[0][j].items()):
            if 0<=m<=K: u[j][l][m]=int((X_(j,(m,l))*arb(2)**PB+arb(0.5)).floor().mid().unique_fmpz())
    miss=0
    ex=dict(zip(bl['key'],bl['rows']))
    for (j,m,l),r in ex.items():
        T=[(b,int(z.p)*(bl['da'][b]//int(z.q))) for b,z in r.items()]; tmax=max([tmax]+[abs(t) for _,t in T]); val_=sum(t*vi[b] for b,t in T)
        x=val_*(sgn**(abs(m-bl['a0'])%2))
        if m<0:
            assert x==0; continue
        assert m>=0; wd=max(wd,abs(x-u[j][l][m])); u[j][l][m]=x
    say('exact coefficients put in; largest change %d bits, largest entry of the transformation %d bits'%(wd.bit_length(),tmax.bit_length()))
    for f in u:
        for l in f:
            while l and l[-1]==0: l.pop()
        while f and not f[-1]: f.pop()
    BL=dict(C={'1':0,'0+':Q,'0-':Q,'inft':0}[PT],R=R,Q=Q,P=PB,s0=sg[0]*2//sg[1],a0=bl['a0'],u=[[[l] for l in f]+[[[]] for _ in range(max(map(len,u))-len(f))] for f in u])
    if far: BL.update(q=qx,a=ax,A=Ag)
    say('coefficients: sizes',['2^%d'%(max([abs(l[m]) if m<len(l) else 0 for f in u for l in f]+[0]).bit_length()-PB) for m in (0,1,2,5,10,20,K//2,K)],'digits',sum(len(str(abs(x))) for f in u for l in f for x in l))
    try: es,nn_,err=rl.block_check(IS,BL,far); e_=max(float(x) for f in err for x in f) if far else float(err); say('BLOCK',sg,'residual (order, bits)',es,'error for each component %.1e'%e_); BL['es']=es
    except ValueError as ee: say('BLOCK',sg,'FAILED',ee)
    blocks_out.append(BL)
pickle.dump(dict(blocks=blocks_out,PT=PT,sub=sub,kind='far' if far else 'finite'),open('row/trial/leg_%s.pkl'%OUT,'wb')); say('done')
