"""Exact (V) for f3h on rays: alpha_l -> t^{w_l} alpha_l, Laurent series in t with coefficients in Q[alpha,d,iL] (iL = 1/lead L, L polynomial in alpha);
zero test and class comparison after clearing (multiply by prod L^E, iL -> 1/L): exact, d symbolic. Same formulas as hs.orderd (mod p)."""
import sys,os,pickle,json,time
from fractions import Fraction as Fr
from flint import fmpq_mpoly_ctx,Ordering,fmpq_poly,fmpq
H=os.path.dirname(os.path.abspath(__file__))
VN=['a0','a1','a2','a3','a4','a5','d','iV1','iV2','iN0','iN1','iN2','iN12']
R=fmpq_mpoly_ctx.get(VN,Ordering.degrevlex); G=R.gens(); A=G[:6]; dS=G[6]; IV={'V1':G[7],'V2':G[8],'N0':G[9],'N1':G[10],'N2':G[11],'N12':G[12]}
ONE=R.constant(1); ZR=R.constant(0); K=int(os.environ.get('KS','8'))
V1=A[1]+A[4]; V2=A[2]+A[5]
def Ndef(Ks):
    Dn=ONE
    for j in Ks: Dn=Dn*(V1,V2)[j]
    Nb=A[3]*Dn
    for j in Ks:
        q=A[(1,2)[j]]*A[(4,5)[j]]
        for k in Ks:
            if k!=j: q=q*(V1,V2)[k]
        Nb=Nb+q
    return Dn,Nb,A[0]*Dn+Nb
NAME={():'N0',(0,):'N1',(1,):'N2',(0,1):'N12'}
class S:
    __slots__=('o','c')
    def __init__(s,o,c):
        i=0
        while i<len(c) and c[i]==0: i+=1
        if i==len(c): s.o=10**6; s.c=[ZR]*K
        else: s.o=o+i; s.c=(list(c[i:])+[ZR]*K)[:K]
    def __mul__(a,b):
        if a.o>=10**5 or b.o>=10**5: return ZS
        r=[ZR]*K
        for i,x in enumerate(a.c):
            if x!=0:
                for j in range(K-i):
                    if b.c[j]!=0: r[i+j]=r[i+j]+x*b.c[j]
        return S(a.o+b.o,r)
    def __add__(a,b):
        if a.o>b.o: a,b=b,a
        if b.o>=10**5: return a
        dd=b.o-a.o
        if dd>=K: return a
        r=list(a.c)
        for i in range(K-dd): r[i+dd]=r[i+dd]+b.c[i]
        return S(a.o,r)
    def scale(a,k): return S(a.o,[x*k for x in a.c]) if a.o<10**5 else ZS
ZS=S(10**6,[])
def wpoly(P,w):   # series of polynomial P(t^w alpha)
    g={}
    for e,c in P.to_dict().items():
        o=sum(int(e[l])*w[l] for l in range(6)); g.setdefault(o,{})[e]=c
    o=min(g); return S(o,[R.from_dict(g[o+k]) if o+k in g else ZR for k in range(K)])
def winv(P,w,iv):  # series of 1/P ; lead L, iv = symbol for 1/L
    s=wpoly(P,w); r=[iv]
    for n in range(1,K):
        q=ZR
        for j in range(1,n+1):
            if s.c[j]!=0 and r[n-j]!=0: q=q+s.c[j]*r[n-j]
        r.append(-iv*q)
    return S(-s.o,r),s.c[0]
def wnpow(P,w,iv,q):  # (P/(t^o L))^q, normalised to 1 + ...
    s=wpoly(P,w); a=[ONE]+[x*iv for x in s.c[1:]]; r=[ONE]
    for n in range(1,K):
        z=ZR
        for j in range(1,n+1):
            if a[j]!=0 and r[n-j]!=0: z=z+(q*j-(n-j))*a[j]*r[n-j]
        r.append(z*fmpq(1,n))
    return S(0,r),s.c[0],s.o
def expm(phi):     # exp(-phi), phi.o>0
    r=S(0,[ONE]+[ZR]*(K-1)); t=r
    for k in range(1,K):
        t=(t*phi).scale(fmpq(-1,k))
        if t.o>=K: break
        r=r+t
    return r
def pows(x,n):
    r=[S(0,[ONE]+[ZR]*(K-1))]
    for _ in range(n): r.append(r[-1]*x)
    return r
LEAD={}
def clear(X):
    """exact polynomial in alpha,d equal to X * prod L_k^E_k with i_k -> 1/L_k : reverse the i-exponents, then substitute i_k -> L_k (one compose, in C)"""
    if X==0: return X
    dct=X.to_dict(); E=[max(int(e[7+k]) for e in dct) for k in range(6)]
    rev=R.from_dict({tuple(int(z) for z in e[:7])+tuple(E[k]-int(e[7+k]) for k in range(6)):c for e,c in dct.items()})
    L=list(LEAD.values()); return rev.compose(*G[:7],*L)
def same(X,Y): return clear(X-Y)==0
# exact outer means, d symbolic: <D0^i D3^j> = sum c r^n y^yy
from qd import Q as QQ,D as DQ
_o={}
def outer(i,j):
    if (i,j) in _o: return _o[i,j]
    def mul(a,b):
        t={}
        for k,v in a.items():
            for l,u in b.items(): q=tuple(x+y for x,y in zip(k,l)); t[q]=t.get(q,0)+v*u
        return t
    a={(1,0,0):1,(0,1,1):2,(0,0,2):-1}; b={(1,0,0):1,(0,1,1):2,(0,0,2):-1,(0,1,0):-2,(0,0,1):2}; t={(0,0,0):1}
    for _ in range(i): t=mul(t,a)
    for _ in range(j): t=mul(t,b)
    from functools import lru_cache
    @lru_cache(None)
    def mean(n,l):
        if l%2: return QQ(0)
        if l==0: return QQ(1) if n==0 else QQ(1,2)*(DQ+2*(n-1))*mean(n-1,0)
        return QQ(1,2)*((2*n*mean(n-1,l) if n else QQ(0))-(l-1)*mean(n,l-2))
    r={}
    for (n,l,y),v in t.items():
        q=mean(n,l)
        if q and v: kk=(n+l//2,y); r[kk]=r.get(kk,QQ(0))+q*v
    _o[i,j]={k:v for k,v in r.items() if v}; return _o[i,j]
def qd2R(q,LCM):   # Q(d) element times LCM(d) -> polynomial in d inside R
    p=q.n*(LCM/q.m); assert p.denominator()==1 if hasattr(p,'denominator') else True
    return sum((R.constant(fmpq(p[k]))*dS**k for k in range(p.degree()+1)),ZR)
NU={0:1,1:1,2:1,3:4,4:2,5:2}
def load(ins='true'):
    T=pickle.load(open(f'{H}/hobj_{ins}.pkl','rb'))
    return {k:[({md:{kk:QQ(_parse(a),QQ(_parse(b))) for kk,(a,b) in p.items()} for md,p in o.items()},QQ(_parse(s1),QQ(_parse(s2)))) for o,s1,s2 in v] for k,v in T.items()}
def _parse(s): return fmpq_poly([fmpq(Fr(z).numerator,Fr(z).denominator) for z in s]) if s else fmpq_poly([])
def combine(terms):
    tot={}
    for o,s in terms:
        for md,p in o.items():
            q=tot.setdefault(md,{})
            for k,v in p.items(): q[k]=q.get(k,QQ(0))+v*s
    return {md:{k:v for k,v in p.items() if v} for md,p in tot.items()}
TOPA=int(os.environ.get('TOPA','2'))
def pord(P,w): return min(sum(int(e[l])*w[l] for l in range(6)) for e in P.to_dict())
def ray(tot,w,LCM,detail=False):
    """all class coefficients of absolute order <= TOPA, exactly; K chosen from exact lowest orders of the pieces"""
    global LEAD,K
    w=list(w); mw=sum(NU[l]*w[l] for l in range(6)); TOPI=TOPA-mw
    oV=[pord(V1,w),pord(V2,w)]; oA=[w[l] for l in range(6)]
    oW=[-oV[0],-oV[1]]; oX=[oA[4]-oV[0],oA[5]-oV[1]]; oD=[oA[1]+oX[0],oA[2]+oX[1]]
    info=[]; low=10**6
    for md,p in tot.items():
        if not p: continue
        Ks=tuple(j for j in (0,1) if md[j]=='K'); Dn,Nb,Nm=Ndef(Ks); oR=pord(Dn,w)-pord(Nm,w); oY=pord(Nb,w)-pord(Nm,w)
        oB=min([oA[3]]+[oD[j] for j in Ks]); oph=min([oB+oY]+[(oA[(1,2)[j]] if md[j]=='S' else oA[(4,5)[j]]+oX[j]) for j in (0,1)])
        if oph<0: continue
        pre=2*oR+2*oW[0]+2*oW[1]
        for k in p:
            ot=min(n*oR+yy*oY for (n,yy) in outer(k[4],k[5]))
            om=k[0]*oW[0]+k[1]*oX[0]+k[2]*oW[1]+k[3]*oX[1]+k[6]*oD[0]+k[7]*oD[1]+ot+pre; low=min(low,om)
        info.append((md,p,Ks,Dn,Nb,Nm,oR,oY,pre))
    if low>TOPI: return [],low+mw
    K=TOPI-low+1; LEAD={}
    for nm,P in (('V1',V1),('V2',V2)): LEAD[nm]=wpoly(P,w).c[0]
    for Ks in NAME: LEAD[NAME[Ks]]=wpoly(Ndef(Ks)[2],w).c[0]
    LEAD={k:LEAD[k] for k in ('V1','V2','N0','N1','N2','N12')}
    W=[winv(V1,w,IV['V1'])[0],winv(V2,w,IV['V2'])[0]]; a=[wpoly(A[l],w) for l in range(6)]
    X=[a[4]*W[0],a[5]*W[1]]; Dl=[a[1]*X[0],a[2]*X[1]]; Ee=[a[4]*X[0],a[5]*X[1]]
    qp=(dS-4)*fmpq(1,2); cls=[]; nsk=0; nmon=0
    for md,p,Ks,Dn,Nb,Nm,oR,oY,pre in info:
        nm=NAME[Ks]; rS,_=winv(Nm,w,IV[nm]); r=wpoly(Dn,w)*rS; y=wpoly(Nb,w)*rS
        b=a[3]
        for j in Ks: b=b+Dl[j]
        ph=b*y
        for j in (0,1): ph=ph+(a[(1,2)[j]] if md[j]=='S' else Ee[j])
        assert ph.o>=0
        mx=lambda i:max(k[i] for k in p)
        pw=[pows(W[0],mx(0)),pows(X[0],mx(1)),pows(W[1],mx(2)),pows(X[1],mx(3))]; dp=[pows(Dl[0],mx(6)),pows(Dl[1],mx(7))]
        nmax=max(n for k in p for (n,_) in outer(k[4],k[5]))+2; ymax=max(yy for k in p for (_,yy) in outer(k[4],k[5]))
        rp=pows(r,nmax); yp=pows(y,ymax); gr={}; v=ZS
        for k,c in p.items(): gr.setdefault(k[4:6],[]).append((k,c))
        for ij,l in gr.items():
            ot=min(n*oR+yy*oY for (n,yy) in outer(*ij))
            u=ZS
            for k,cc in l:
                om=k[0]*oW[0]+k[1]*oX[0]+k[2]*oW[1]+k[3]*oX[1]+k[6]*oD[0]+k[7]*oD[1]
                if om+ot+pre>TOPI: nsk+=1; continue
                nmon+=1; u=u+(pw[0][k[0]]*pw[1][k[1]]*pw[2][k[2]]*pw[3][k[3]]*dp[0][k[6]]*dp[1][k[7]]).scale(qd2R(cc,LCM))
            if u.o>=10**5: continue
            t=ZS
            for (n,yy),cc in outer(*ij).items(): t=t+(rp[n]*yp[yy]).scale(qd2R(cc,LCM))
            v=v+u*t
        fac=S(0,[ONE]+[ZR]*(K-1)); lead_ui=ONE; o_ui=0
        for j in Ks: s_,L_,o_=wnpow((V1,V2)[j],w,IV[('V1','V2')[j]],qp); fac=fac*s_; lead_ui=lead_ui*L_; o_ui+=o_
        for P_,iv in ((Nm,IV[nm]),(V1,IV['V1']),(V2,IV['V2'])): s_,L_,o_=wnpow(P_,w,iv,-qp); fac=fac*s_; lead_ui=lead_ui*iv; o_ui-=o_
        v=v*rp[2]*W[0]*W[0]*W[1]*W[1]*fac
        if ph.o==0: c0=ph.c[0]; v=v*expm(S(0,[ZR]+ph.c[1:]))
        else: c0=ZR; v=v*expm(ph)
        hit=None
        for q in cls:
            if q['o']==o_ui and same(q['lead'],lead_ui) and same(q['c0'],c0): hit=q; break
        if hit is None: hit=dict(o=o_ui,lead=lead_ui,c0=c0,v=ZS,modes=[]); cls.append(hit)
        hit['v']=hit['v']+v; hit['modes'].append(md); hit.setdefault('parts',[]).append((md,v))
    out=[]
    for q in cls:
        v=q['v']; m=None
        if v.o<10**5:
            for i in range(K):
                if v.o+i>TOPI: break
                if clear(v.c[i])!=0: m=v.o+i+mw; break
        out.append(dict(margin=m,top=TOPA,kappa=-q['o'],modes=q['modes'],parts=q['parts'],o=v.o,mw=mw,lead=q['lead'],c0=q['c0']))
    return out,low+mw
if __name__=='__main__':
    mode=sys.argv[1]; ins=os.environ.get('INS','true'); T=load(ins); RY=[tuple(map(int,l.split())) for l in open(H+'/../../fans/rays/h.txt')]
    sel=sys.argv[2] if len(sys.argv)>2 else 'all'; chunk=sys.argv[3] if len(sys.argv)>3 else '0/1'; ci,cn=map(int,chunk.split('/'))
    LCM=fmpq_poly([1])
    for k,v in T.items():
        for o,s in v:
            for p in o.values():
                for c in p.values(): LCM=LCM*c.m//LCM.gcd(c.m)
    for n in range(8):
        for j in range(8-n):
            for c in outer(n,j).values(): LCM=LCM*c.m//LCM.gcd(c.m)
    tot=combine(T[sel]); res={}; t0=time.time()
    for w in RY[ci::cn]:
        r,low=ray(tot,w,LCM); res[str(w)]=dict(classes=[{k:v for k,v in q.items() if k in ('margin','top','kappa','modes')} for q in r],lowest_piece_order=low)
        ms=[q['margin'] if q['margin'] is not None else '>%d'%TOPA for q in r]
        print(sel,ins,w,'lowest piece order',low,'classes',len(r),'margins',ms,'kappa',[q['kappa'] for q in r],round(time.time()-t0,1),'s',flush=True)
    json.dump(res,open(f'{H}/res_{sel}_{ins}_{ci}.json','w'))
