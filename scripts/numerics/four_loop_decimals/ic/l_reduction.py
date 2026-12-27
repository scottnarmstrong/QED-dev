"""The integrals over L and their reduction modulo total derivatives in L (modulo a prime)."""
import sys
from kernel_closure import *
NM={'1/y':'E','e6':'F','(n/r-1)/w':'N','s/yq':'Q','l(1/r-1/n)':'A','1':'1','JK':'JK','JL':'JL'}
V=['E','F','N','Q','A']; COMP=[(v,k) for v in V for k in (0,1)]+[(c,k) for c in ('1','JK') for k in (0,1,2)]; CI={c:i for i,c in enumerate(COMP)}
cs0=certs(6,1,2,1); BN=[n for n in names if n in NM]
class LP:
    """data at a point L: matrices dK, dL on v, T coefficients"""
    def __init__(o,K,L,seed=1):
        o.K,o.L=K,L; C=Ctx(K,L,N=16,seed=seed); fl=[F[n] for n in BN]; T=Tterms(C); els=[n for n in BN if NM[n] in V]
        tg=[lambda pt:evalterms(C,pt,T)]+[(lambda pt,x=x,d=d:dterms(C,pt,F[x],d)) for d in 'KL' for x in els]
        out,ind,sz=reduce(C,cs0,fl,tg); assert None not in out
        R=[{NM[BN[i]]:v for i,v in r.items()} for r in out]; o.T=R[0]; o.D={}
        for i,(d,x) in enumerate((d,x) for d in 'KL' for x in els): o.D[d,NM[x]]=R[1+i]
        iD=inv(L*(L+4)); o.dJ=(2*iD%p,-(L+2)*iD%p); iK=inv(K*(K+4)); o.dJK=(2*iK%p,-(K+2)*iK%p)
        o.den={'L':L,'M':(L+4)%p,'d':(K-L)%p,'z':((K-L)**2+8*(K+L)+16)%p}
    def f(o,e): 
        v=1
        for c,k in e: v=v*(pow(o.den[c],k,p) if k>=0 else pow(inv(o.den[c]),-k,p))%p
        return v
    def lin(o,d,k):
        """dict over {E,..,1,JK,JL} times J^k -> COMP vector"""
        r=[0]*len(COMP)
        for c,x in d.items():
            if c=='JL': r[CI['1',k+1]]+=x
            else: r[CI[c,k]]+=x
        return r
    def dv(o,d,c,k):
        """d/dL or d/dK of comp (c,k)"""
        r=[0]*len(COMP)
        if c in V: r=o.lin(o.D[d,c],k)
        elif c=='JK' and d=='K': r[CI['1',k]]+=o.dJK[0]; r[CI['JK',k]]+=o.dJK[1]
        if d=='L' and k: r[CI[c,k-1]]+=k*o.dJ[0]; r[CI[c,k]]+=k*o.dJ[1]
        return [x%p for x in r]
    def main(o):
        K,L=o.K,o.L; M=(L+4)%p; r={c:x for c,x in o.T.items()}; add=lambda c,x:r.__setitem__(c,(r.get(c,0)+x)%p)
        # -16(bK+bL)-16+8(2-L)JL+8(2-K)JK-2ct X, X=4(2-K)JK-8bK-8, ct=3/(L+4), b=2-(K+4)J/2
        add('1',-64-16); add('JK',8*(K+4)+8*(2-K)); add('JL',8*M+8*(2-L)); ct=3*inv(M)
        add('JK',-2*ct*(4*(2-K)+4*(K+4))); add('1',-2*ct*(-24))
        ik=inv(K); r={c:x*ik%p for c,x in r.items()}; t=inv(L*M%p*M)
        add('1',12*(L*L+4*L+12)*t-8*ct); add('JL',-72*(L+2)*t)
        a0=(-5*inv(9)+4*inv(3*L))%p; a1=(L-2)*M*inv(6*L)%p
        x=o.lin(r,0); y=o.lin(r,1); return [(a0*u+a1*v)%p for u,v in zip(x,y)]
def nm(m): return (m[0] if m[1]==0 else m[0]+'J'+('' if m[1]==1 else str(m[1])))+'['+''.join(a+(str(b) if b!=1 else '') for a,b in m[2] if b)+']'
def reduceL(P,cols,forms,tg):
    """cols: certs (c,k,e), forms same; tg list of functions P->vector"""
    n=len(COMP); M=[[] for _ in range(n*len(P))]
    for a,o in enumerate(P):
        vecs=[]
        for c,k,e in cols:
            f=o.f(e); lg=sum(j*(inv(o.den[x])) for x,j in e)%p; v=[f*x%p for x in o.dv('L',c,k)]; v[CI[c,k]]=(v[CI[c,k]]+f*lg)%p; vecs.append(v)
        for c,k,e in forms: v=[0]*n; v[CI[c,k]]=o.f(e); vecs.append(v)
        for t in tg: vecs.append(t(o))
        for j in range(n): M[a*n+j]=[v[j] for v in vecs]
    nc,nf,nt=len(cols),len(forms),len(tg); W=nc+nf+nt
    m=nmod_mat(len(M),W,[x%p for r in M for x in r],p); E,rk=m.rref(); piv=[];c=0
    for i in range(rk):
        while int(E[i,c])==0: c+=1
        piv.append(c);c+=1
    out=[]
    for j in range(nt):
        c=nc+nf+j; out.append(None if c in piv else {piv[i]:int(E[i,c]) for i in range(rk) if int(E[i,c]) and piv[i]<c})
    return out,[c-nc for c in piv if nc<=c<nc+nf],(len(M),nc,nf,rk)
def dKf(m):
    c,k,e=m
    def t(o):
        f=o.f(e); v=[f*x%p for x in o.dv('K',c,k)]; dl=0
        for x,j in e:
            if x=='d': dl+=j*inv(o.den['d'])
            if x=='z': dl+=j*inv(o.den['z'])*(2*(o.K-o.L)+8)
        v[CI[c,k]]=(v[CI[c,k]]+f*dl)%p; return v
    return t
def rng(comps,lo,hi,mlo): return [(c,k,tuple(x for x in (('L',i),('M',m)) if x[1])) for c,k in comps for m in range(mlo,1) for i in (range(lo,hi+1) if m==0 else range(0,1))]
def cost(m):
    c,k,e=m; d=dict(e); return ({'1':0,'JK':1,'E':2,'N':3,'F':4,'Q':5,'A':6}[c]+7*k, abs(d.get('L',0))+2*abs(d.get('M',0))+(d.get('L',0)<0))
def closureL(P,cols,forms,show=True):
    done={}; tg=[('main',lambda o:o.main())]
    while tg:
        out,ind,sz=reduceL(P,cols,forms,[t for _,t in tg]); new=set(); nc=len(cols)
        for (x,_),r in zip(tg,out):
            done[x]=None if r is None else {forms[c-nc]:v for c,v in r.items() if nc<=c<nc+len(forms)}
            if done[x]: new|=set(done[x])
            if show: print(x if x=='main' else 'dK '+nm(x),'->',None if r is None else ' '.join(nm(m) for m in done[x]),flush=True)
        tg=[(m,dKf(m)) for m in sorted(new,key=cost) if m not in done]
    if show: print('size',sz,'independent forms',' '.join(nm(forms[i]) for i in ind))
    return done
