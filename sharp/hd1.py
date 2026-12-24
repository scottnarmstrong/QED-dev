"""f3h subtracted margins at generic d (undamped soft terms, on-shell mass, exact U^(-d/2)).
python3 hd1.py d cap start step limit_seconds [mode] ; mode: all noC noCD bare uv ; env UP=0 keeps U^-2; RND=n random directions instead of rays"""
import sys,os,time,random
_a=sys.argv; CAP,ST,STEP,LIM=int(_a[2]),int(_a[3]),int(_a[4]),float(_a[5]); MODE=_a[6] if len(_a)>6 else 'all'; UPW=os.environ.get('UP','1')=='1'
from hd0 import *
from ser import *; from ser import num
A_=Aos(c);B_=Bos(c);AB_=Aos(B_); assert AB_==Bos(A_)
wt=lambda k:2*k[4]+k[5]
def e8(p,a=0,b=0): return {k+(a,b):v for k,v in p.items()}
def lin(*t):
    r={}
    for p,s in t:
        for k,v in p.items(): r[k]=r.get(k,Q(0))+v*s
    return {k:v for k,v in r.items() if v}
def Cface(p,ds,J=2):    # C-weights 0..J of p*exp(-sum delta_j D3)
    r={}; q=e8(p); f=Q(1)
    for n in range(J+1):
        r=lin((r,Q(1)),({k:v for k,v in q.items() if wt(k)<=J},f)); f=f*Q(-1,n+1); t={}
        for d in ds:
            for k,v in q.items(): z=k[:5]+(k[5]+1,)+((k[6]+1,k[7]) if d==0 else (k[6],k[7]+1)); t[z]=t.get(z,Q(0))+v
        q=t
    return r
def red(p):             # delta w = x(1-x)
    r={}
    def go(k,v):
        for wi,xi,di in ((0,1,6),(2,3,7)):
            if k[wi] and k[di]:
                a=list(k); a[wi]-=1;a[di]-=1;a[xi]+=1; b=a[:]; b[xi]+=1; go(tuple(a),v); go(tuple(b),-v); return
        r[k]=r.get(k,Q(0))+v
    for k,v in p.items(): go(k,v)
    return {k:v for k,v in r.items() if v}
CC=red(lin((Cface(c,(0,1)),1),(Cface(A_,(1,)),-1),(Cface(B_,(0,)),-1),(Cface(AB_,()),1)))
# D face: leading D weight of (1-B)c must be G(x2) D3 (D3+2 x1)
gb=pa(c,B_,-1); s=lambda k:2*k[0]+k[1]+cw(k); assert min(s(k) for k in gb)==2; lead=sel(gb,lambda k:s(k)==2)
G={(0,0)+k[2:4]+(0,0):v for k,v in lead.items() if k[:2]==(0,0) and k[4:]==(0,2)}
faceD=lead==pm(G,pa(pm(D3,D3),ps(pm(X1,D3),2)))
m1=pa(pa(ps(W1,d_*h),ps(X1,2)),mono(x1=2),-1); x1b=pa(pa(ONE,mono(-2,x1=1)),mono(1,x1=2))
Df=pm(pm(G,D3),pa(pm(x1b,D3),m1)); DA=pm(pm(G,D3),m1)
CDb=red(lin((Cface(Df,(0,)),1),(Cface(DA,()),-1)))
s8=lambda p:{(k[2],k[3],k[0],k[1],k[4],k[5],k[7],k[6]):v for k,v in p.items()}
n8=lambda p:num(e8(p))
g=[('1',1,n8(c),(0,1)),('A',-1,n8(A_),(1,)),('B',-1,n8(B_),(0,)),('AB',1,n8(AB_),())]
DDt=[('D',-1,n8(Df),(0,)),('DA',1,n8(DA),()),('E',-1,num(s8(e8(Df))),(1,)),('EB',1,num(s8(e8(DA))),())]
CT_=[('C',-1,num(CC),())]; CD=[('CD',1,num(CDb),()),('CE',1,num(s8(CDb)),())]
T=dict(all=g+DDt+CT_+CD,bare=g[:1],uv=g,noC=g+DDt,noCD=g+DDt+CT_,noA=[q for q in g+DDt+CT_+CD if q[0] not in('A','AB','DA')],noD=[q for q in g+DDt+CT_+CD if q[0] not in('D','DA','CD')],noE=[q for q in g+DDt+CT_+CD if q[0] not in('E','EB','CE')],altA=[(a,b*8*iv(7)%P if a=='A' else b,p,k) for a,b,p,k in g+DDt+CT_+CD],altC=[(a,b*8*iv(7)%P if a=='C' else b,p,k) for a,b,p,k in g+DDt+CT_+CD],altD=[(a,b*8*iv(7)%P if a=='D' else b,p,k) for a,b,p,k in g+DDt+CT_+CD])[MODE]
nu={0:1,1:1,2:1,3:4,4:2,5:2}
import ser as _s; KS=_s.K; SER=_s.S
def npow(x,q):        # (x/lead)^q mod P
    iL=iv(x.c[0]); a=[z*iL%P for z in x.c]; r=[1]+[0]*(KS-1)
    for n in range(1,KS): r[n]=iv(n)*sum((q*j-(n-j))*a[j]*r[n-j] for j in range(1,n+1))%P
    return SER(0,r)
QP=(DD-4)*iv(2)%P
def orderd(terms,w,al):
    R=Ray(w,al,2); grp={}; mw=sum(nu[l]*w[l] for l in w); raw=10**6
    for nm,sg,p,keep in terms:
        v,ph=R.poly(p,keep)
        if ph.o<0: continue
        c0=ph.c[0] if ph.o==0 else 0; v=v*expm(SER(0,[0]+ph.c[1:]) if ph.o==0 else ph); raw=min(raw,v.o); key=c0
        if UPW:
            u=R.outerdata(keep)[0][1]*R.w[0]*R.w[1]; v=v*npow(u,QP); key=(c0,-u.o,u.c[0])
        grp[key]=grp.get(key,ZERO)+v.scale(sg%P)
    global GR; GR=[(v.o+mw,k[1]) for k,v in grp.items()] if UPW else []
    return min([v.o for v in grp.values()]+[10**6])+mw,raw+mw
if __name__=='__main__':
    print('d',DD,MODE,'U^-d/2' if UPW else 'U^-2','| D face = G(x2) D3(D3+2x1):',faceD,'| C face keys (i,j):',{k[4:6] for k in CC},len(CC),'| CD',{k[4:6] for k in CDb},flush=True)
    import uv; from forest import *
    fm=uv.Fam('h',DD); e=uv.els(fm); named=lambda s:[tuple(e[q] for q in t) if t!='1' else () for t in s.split()]
    fo=named("1 A B AB C AC BC ABC D AD BD ABD E AE BE ABE DC ADC EC BEC")
    rg=random.Random(7); al={l:rg.randrange(1,P) for l in range(6)}; t0=time.time(); mn=99; bad=[]; hist={}; n=0; from fractions import Fraction as Fr; up=dn=None; arg=[None,None]
    if os.environ.get('RND'):
        r2=random.Random(100+ST); rs=[]; tv=testvecs(fm,fo,{tuple(z-min(w) for z in w) for w in [[r2.randrange(8) for _ in range(6)] for _ in range(int(os.environ['RND']))]}); mine=tv
    else: rs=enumrays(fanpolys(fm,fo),6,CAP); tv=sorted(testvecs(fm,fo,rs),key=lambda w:(max(w)-min(w),w)); mine=tv[ST::STEP]
    for v in mine:
        if time.time()-t0>LIM: break
        b,rw=orderd(T,{l:v[l] for l in range(6)},al); n+=1; mn=min(mn,b); b=min(b,99); hist[b]=hist.get(b,0)+1
        for m_,o_ in GR:
            if 0<m_<10**5 and o_>0 and (up is None or Fr(2*m_,o_)<up): up=Fr(2*m_,o_); arg[0]=(v[:6],m_,o_)
            if 0<m_<10**5 and o_<0 and (dn is None or Fr(2*m_,-o_)<dn): dn=Fr(2*m_,-o_); arg[1]=(v[:6],m_,o_)
        if b<=0: bad.append((v[:6],b,rw))
    import ser as _q; print('  window',_q.K,'d',DD,MODE,'cap',CAP,'rays',len(rs),'max entry',max(map(max,rs),default=0),'vectors',len(tv),'done',n,'of',len(mine),'min margin',mn,'hist',dict(sorted(hist.items())),'nonpositive',len(bad),bad[:6],'| d-4 upper',up,arg[0],'lower',None if dn is None else -dn,arg[1],round(time.time()-t0),'s',flush=True)
