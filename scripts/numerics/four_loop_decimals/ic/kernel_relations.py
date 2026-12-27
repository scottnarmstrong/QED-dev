"""The one-variable integrals over s at fixed (K, L) modulo a large prime, and their reduction modulo total derivatives."""
import random,time,sys
from flint import nmod_mat
import os
p=2**61-1; h=pow(2,-1,p); inv=lambda x:pow(x%p,-1,p)
NT=10
def smul(a,b):
    r=[0]*NT
    for i,x in enumerate(a[1]):
        if x:
            for j in range(NT-i): r[i+j]+=x*b[1][j]
    return (a[0]+b[0],[x%p for x in r])
def sinv(a):
    A=a[1]; i0=inv(A[0]); r=[i0]
    for k in range(1,NT): r.append(-i0*sum(A[j]*r[k-j] for j in range(1,k+1))%p)
    return (-a[0],r)
def ssqrt(A):
    r=[1]
    for k in range(1,NT): r.append((A[k]-sum(r[j]*r[k-j] for j in range(1,k)))*h%p)
    return r
def pad(l): return [x%p for x in l]+[0]*(NT-len(l))
class Ctx:
    def __init__(o,K,L,N=60,seed=1):
        o.K,o.L=K%p,L%p; S=(K+L)%p; R=random.Random(seed)
        # polynomials in s (low->high): value,d_K,d_L
        o.poly={'s':[0,1],'t':[-4,1],'n':[S,1],'a':[K,1],'b':[L,1],'r':[S*S-4*K*L,2*S,1],'q':[S*S-4*K*L,2*S+K*L,1]}
        o.dK={'n':[1],'a':[1],'r':[2*S-4*L,2],'q':[2*S-4*L,2+L]}; o.dL={'n':[1],'b':[1],'r':[2*S-4*K,2],'q':[2*S-4*K,2+K]}
        o.P=[]
        ev=lambda c,s:sum(x*pow(s,i,p) for i,x in enumerate(c))%p
        for _ in range(N):
            s=R.randrange(5,p); b={}
            for c,P in o.poly.items():
                v=ev(P,s); iv=inv(v); b[c]=(v,iv,ev([i*x for i,x in enumerate(P)][1:],s)*iv%p,ev(o.dK.get(c,[0]),s)*iv%p,ev(o.dL.get(c,[0]),s)*iv%p)
            n,r2,w2,iq=b['n'][0],b['r'][0],s*(s-4)%p,b['q'][1]
            o.P.append((b,{'s':(n*r2+2*K*L*w2)*iq%p,'L':-K*w2*(s+K-L)*iq%p,'K':-L*w2*(s+L-K)*iq%p}))
        # series at infinity x=1/s, form (val,coefs) meaning x^val
        o.S={c:(-(len(P)-1),pad(P[::-1])) for c,P in o.poly.items()}
        o.ir=sinv((-1,ssqrt(o.S['r'][1]))); o.iw=sinv((-1,ssqrt(pad([1,-4]))))
        # l = ln s + lam(x): d_s l = sum -> integrate; l' = (n r2+2KL w2)/(q r w)
        w2=smul(o.S['s'],o.S['t']); num=[(x+2*K*L*y)%p for x,y in zip(smul(o.S['n'],o.S['r'])[1],[0]+w2[1][:-1])]
        lp=smul(smul((-3,num),sinv(o.S['q'])),smul(o.ir,o.iw)); assert lp[0]==1 and lp[1][0]==1
        o.lam=(0,[0]+[-lp[1][k]*inv(k)%p for k in range(1,NT)])  # l=ln s+const0+..: const=0? checked below
        o.cache={}
    def ser(o,e):
        r=(0,pad([1]))
        for c,k in e:
            if k:
                if (c,k) not in o.cache:
                    b=o.S[c] if k>0 else sinv(o.S[c]); q=b
                    for _ in range(abs(k)-1): q=smul(q,b)
                    o.cache[c,k]=q
                r=smul(r,o.cache[c,k])
        return r
    def val(o,pt,e,dr=None):
        b=pt[0]; v=1; d=0; i={'s':2,'K':3,'L':4}.get(dr)
        for c,k in e:
            if k:
                v=v*pow(b[c][0] if k>0 else b[c][1],abs(k),p)%p
                if i: d+=k*b[c][i]
        return v,v*d%p
    def dcol(o,pt,comp,e,dr):
        """derivative of a*(l,1/y,l/r,1/w)[comp]"""
        b,lx=pt; a,da=o.val(pt,e,dr); i={'s':2,'K':3,'L':4}[dr]; dr2=b['r'][i]*h; dw=(b['s'][i]+b['t'][i])*h; ir2=b['r'][1]; v=[0]*4
        if comp==0: v[0]=da; v[1]=a*lx[dr]
        elif comp==1: v[1]=da-a*(dr2+dw)
        elif comp==2: v[2]=da-a*dr2; v[3]=a*lx[dr]*ir2
        else: v[3]=da-a*dw
        return [x%p for x in v]
    def asy(o,comp,e):
        """(log part series, nonlog series)"""
        s=o.ser(e)
        if comp in (1,2): s=smul(s,o.ir)
        if comp in (1,3): s=smul(s,o.iw)
        if comp in (0,2): return s,smul(s,o.lam)
        return None,s
def bad(C,terms,need):
    """terms: list of (coef,comp,e). dict of offending coefficients below order need"""
    acc={}
    for c,comp,e in terms:
        L,N=C.asy(comp,e)
        for tag,s in (('l',L),('n',N)):
            if s is None: continue
            for k,x in enumerate(s[1]):
                if s[0]+k<need and x: acc[tag,s[0]+k]=(acc.get((tag,s[0]+k),0)+c*x)%p
    return {k:v for k,v in acc.items() if v}
def certs(deg,n,r,q):
    c=[]; deg+=(n-1)+2*(r-1)+2*(q-1)
    for i in range(deg+1):
        for comp,e in ((0,(('s',i),('n',-n))),(2,(('s',i),('n',-n),('r',1-r)))): c.append((comp,e))
        for comp in (1,3): c.append((comp,(('s',i),('t',1),('n',-n),('r',(1-r)),('q',-q),)))
    return c
def evalterms(C,pt,terms):
    v=[0]*4
    for c,comp,e in terms: v[comp]+=c*C.val(pt,e)[0]
    return [x%p for x in v]
def dterms(C,pt,terms,dr,dc=None):
    v=[0]*4
    for i,(c,comp,e) in enumerate(terms):
        for t,x in enumerate(C.dcol(pt,comp,e,dr)): v[t]+=c*x
        if dc: v[comp]+=dc[i]*C.val(pt,e)[0]
    return [x%p for x in v]
ZERO=lambda C:[]
def reduce(C,cs,forms,tg):
    """forms: list of term lists; tg: list of functions pt->4-vector"""
    M=[]; zf=ZERO(C)
    for pt in C.P:
        cols=[C.dcol(pt,comp,e,'s') for comp,e in cs]+[evalterms(C,pt,f) for f in zf]+[evalterms(C,pt,f) for f in forms]+[t(pt) for t in tg]
        for k in range(4): M.append([c[k] for c in cols])
    nc,nf=len(cs)+len(zf),len(forms); acc={}
    for i,(comp,e) in enumerate(cs):
        for k,v in bad(C,[(1,comp,e)],1).items(): acc.setdefault(k,{})[i]=v
    for d in acc.values():
        row=[0]*(nc+nf+len(tg))
        for i,v in d.items(): row[i]=v
        M.append(row)
    m=nmod_mat(len(M),nc+nf+len(tg),[x for r in M for x in r],p); E,rk=m.rref(); piv=[];c=0
    for i in range(rk):
        while int(E[i,c])==0: c+=1
        piv.append(c);c+=1
    out=[]
    for j in range(len(tg)):
        c=nc+nf+j; out.append(None if c in piv else {piv[i]-nc:int(E[i,c]) for i in range(rk) if int(E[i,c]) and piv[i]>=nc and piv[i]<c})
    return out,[c-nc for c in piv if nc<=c<nc+nf],(len(M),nc,rk)
def Tterms(C):
    K,L=C.K,C.L; S=K+L
    # l*(g/r)[64(S-2)+64(4-S^2)/n-64KL g]; g=(n-r)/(4KL); 1/r*g=(n/r-1)/(4KL); g^2/r=(n^2+r2-2nr)/r/(16K^2L^2)
    i=inv(4*K*L); N=('n',1); T=[]
    A=64*(S-2)*i%p; B=64*(4-S*S)*i%p; D=-64*K*L*i%p*i%p
    T+=[(A,2,(N,)),(-A,0,()),(B,2,()),(-B,0,(('n',-1),)),(D,2,(('n',2),)),(D,2,(('r',1),)),(-2*D,0,(N,))]
    # 16 beta(2g-1/s)=16 w/s*(..): w/s=(s-4)/w ; r w/s = r2 (s-4)/(y)... (r w = r2 w2/y)
    G=32*(2-K)*(2-L)
    T+=[(32*i,3,(('t',1),N)),(-32*i,1,(('t',1),('r',1))),(-16,3,(('t',1),('s',-1))),(G*i,3,(('s',1),('t',1),N,('q',-1))),(-G*i,1,(('s',1),('t',1),('r',1),('q',-1)))]
    return [(c%p,k,e) for c,k,e in T]
