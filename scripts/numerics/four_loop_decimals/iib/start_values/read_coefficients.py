"""Readers for the coefficients of the systems (library)."""
import pickle, sys
from flint import nmod_poly,nmod_mat,fmpq_poly
p=2**61-1;N=70;inv=lambda a:pow(int(a)%p,-1,p)
def coef(x):
    if isinstance(x,str):
        x=x.replace('-','+-').replace(' ','').replace('*','');c={}
        for t in x.split('+'):
            if not t:continue
            if 'u' in t:
                a,b=t.split('u');e=int(b[1:]) if b else 1;a={'':'1','-':'-1'}.get(a,a)
            else:a,e=t,0
            n,_,d=a.partition('/');c[e]=c.get(e,0)+int(n)*inv(d or 1)
        return [c.get(i,0)%p for i in range(max(c)+1)]
    return [int(a.numerator)*inv(a.denominator)%p for a in x]
P=lambda c:nmod_poly(c,p);X=P([0,1])
def load(which):
    if which=='29':
        M,G=pickle.load(open('../telescope/sys29_a.pkl','rb'));n=29;nm=['F%d'%i for i in range(15)]+['1','x2','x3','y1','y2','z','q']+['L','Lx2','Lx3','Ly1','Ly2','Lz','Lq'];sgn=1
    else:
        nm,M,G=pickle.load(open('../telescope/sys54.pkl','rb'));n=54;nm=['%d:%s%d%s'%(c,k[0],k[1],k[2] or '') for c,k in nm if not isinstance(c,str)] if len(nm)==40 else [str(x) for x in nm]
        nm=nm+['1','x2','x3','y1','y2','z','q','L','Lx2','Lx3','Ly1','Ly2','Lz','Lq'] if len(nm)==40 else nm
    return n,nm,{k:(P(coef(a)),P(coef(b))) for k,(a,b) in M.items()},{k:(P(coef(a)),P(coef(b))) for k,(a,b) in G.items()}
def ser(n,d,at):
    """(valuation, series list) at u=at in x"""
    s=P([at,1]);n,d=n(s),d(s);a=[int(c) for c in n];b=[int(c) for c in d]
    va=next(i for i,c in enumerate(a) if c);vb=next(i for i,c in enumerate(b) if c)
    q=(P(a[va:])*P((b[vb:]+[0]*N)[:N]).inverse_series_trunc(N) if hasattr(P([1]),'inverse_series_trunc') else None)
    if q is None:
        b=b[vb:];i0=inv(b[0]);a=a[va:]+[0]*N;o=[]
        for k in range(N):o.append((a[k]-sum(b[j]*o[k-j] for j in range(1,min(len(b),k+1))))*i0%p)
        q=P(o)
    return va-vb,P([int(c) for c in q][:N])
def run(which,at):
    n,nm,M,G=load(which);J=(P([-1,0,1]),P([0,0,1]));SH=0;E={}
    for (i,j),(a,b) in M.items():
        v,q=ser(a*J[0],b*J[1],at);E[i,j]=(v+1,q);SH=max(SH,-(v+1))
    print(which,'at u=%d'%at,'pole order of M',SH+1)
    A={k:q*P([0]*(v+SH)+[1]) for k,(v,q) in E.items()}   # x^SH * A
    # vectors: (polys of x) with common shift: v = x^-S * poly
    S=0;B=[[P([1]) if i==j else P([]) for j in range(n)] for i in range(n)];hist=[]
    val=lambda q:next((i for i in range(q.degree()+1) if int(q[i])),None) if q else None
    def trunc(q,m):return P([int(q[i]) for i in range(min(m,q.degree()+1))])
    def Dv(v,S):
        """returns x^(S+SH) * D(x^-S v)"""
        o=[]
        for j in range(n):
            w=(X*v[j].derivative()-S*v[j])*P([0]*SH+[1]);o.append(w)
        for (i,j),q in A.items():
            if v[i]:o[j]+=v[i]*q
        return o
    def echelon(rows,m):
        rows=[r for r in rows if any(r)];out=[]
        cols=set(range(n))
        while rows:
            best=None
            for a,r in enumerate(rows):
                for j in range(n):
                    if r[j]:
                        v=val(r[j])
                        if best is None or v<best[0]:best=(v,a,j)
                        if v==0:break
                if best and best[0]==0:break
            if best is None:break
            v,a,j=best;r=rows.pop(a);u=P([int(c) for c in r[j]][v:]);ui=u.inverse_series_trunc(m) if hasattr(u,'inverse_series_trunc') else iser(u,m)
            r=[trunc(q*ui,m) if q else q for q in r];out.append((v,j,r));new=[]
            for t in rows:
                if t[j]:
                    c=P([int(z) for z in t[j]][v:]);t=[trunc(t[k]-c*r[k],m) if r[k] else t[k] for k in range(n)]
                if any(t):new.append(t)
            rows=new
        return out
    def iser(u,m):
        b=[int(c) for c in u];i0=inv(b[0]);o=[]
        for k in range(m):o.append(((1 if k==0 else 0)-sum(b[j]*o[k-j] for j in range(1,min(len(b),k+1))))*i0%p)
        return P(o)
    prec=N
    for it in range(12):
        DB=[Dv(v,S) for v in B];sh=P([0]*SH+[1]);allr=[[q*sh for q in v] for v in B]+DB;S2=S+SH
        e=echelon([[trunc(q,prec) for q in r] for r in allr],prec);assert len(e)==n,len(e)
        d=sum(v for v,_,_ in e)-n*S2;hist.append(d);B=[r for _,_,r in e]
        mn=min(v for v,_,_ in e);S=S2-mn
        if mn:B=[[P([int(c) for c in q][mn:]) if q else q for q in r] for r in B]
        if len(hist)>1 and hist[-1]==hist[-2]:break
    print(' determinant valuations',hist,'stable (regular singular):',len(hist)>1 and hist[-1]==hist[-2])
    # residue: D(B)=R B ; solve by reducing D(B) rows by echelon basis
    e=echelon(B,prec);B=[r for _,_,r in e];R=[]
    for v in B:
        w=Dv(v,S);w=[trunc(q,prec) for q in w];c=[0]*n
        for a,(vv,j,r) in enumerate(e):
            t=w[j]
            if t:
                assert val(t)>=vv+0,('not in lattice',val(t),vv);q=P([int(z) for z in t][vv:]);w=[trunc(w[k]-q*r[k],prec) if r[k] else w[k] for k in range(n)]
                # r carries x^-S, w carries x^-(S+SH): coefficient is x^-SH*q
                c[a]=q
        R.append(c)
    bad=[(a,b) for a in range(n) for b in range(n) if R[a][b] and val(R[a][b])<SH];print(' entries still with a higher pole',len(bad))
    R0=nmod_mat(n,n,[int(R[a][b][SH]) if R[a][b] and R[a][b].degree()>=SH else 0 for a in range(n) for b in range(n)],p)
    tot=0;ex={}
    for h in range(-40,41):
        T=nmod_mat(n,n,[(int(R0[a,b])-(h*inv(2) if a==b else 0))%p for a in range(n) for b in range(n)],p);k=[];Q=T
        while True:
            k.append(n-Q.rank())
            if len(k)>1 and k[-1]==k[-2]:break
            if k[-1]==0:break
            Q=Q*T
        if k[-1]:ex[h/2]=k[:-1] if len(k)>1 else k;tot+=k[-1]
    print(' exponents: {e: dims of ker (R-e)^k}',ex,'sum of multiplicities',tot,'of',n)
    print(' largest negative shift S',S)
    return n,nm,B,S,R0
