"""Item 14: complete fans (exact integers) for (DR1) of all one- and two-loop functions and letters.  alpha -> t^v alpha, t->0.  Order of the integrand at d symbolic:
 omega(d)=o-(d-4)h/2, o=nu.v+ord_v(P)-k h-2h with mean=P/U^k (P polynomial in alpha with coefficients in Q[d]: exact), h=ord_v U.  Polar rays: every exponent piece has order>=0."""
import itertools,sys,numpy as np
from math import gcd
from n_dens import *
n5=['a0','a1','a3','a4','a5']
def exps_(P,ix): return sorted({tuple(int(e[i]) for i in ix) for e in P.to_dict()})
def rays(U_,F_,ix,damped):
    MU=exps_(U_,ix); n=len(ix); groups=[MU]
    if damped: pieces=[]; unit=[tuple(int(i==j) for i in range(n)) for j in range(n)]; groups+=[[(0,)*n,unit[q]] for q,z in enumerate(ix) if z<2]   # E=a0+a1
    else: MF=exps_(F_,ix); groups+=[MF,sorted(set(MF)|set(MU))]
    def prim(v):
        g=0
        for x in v: g=gcd(g,abs(x))
        if g==0: return None
        v=tuple(x//g for x in v); k=next(x for x in v if x); return v if k>0 else tuple(-x for x in v)
    N=sorted({prim(tuple(a-b for a,b in zip(x,y))) for G in groups for x,y in itertools.combinations(G,2)}-{None})
    A=np.array(N,dtype=np.int64); C=np.array(list(itertools.combinations(range(len(N)),n-1)),dtype=np.int32); S=set()
    for b in range(0,len(C),400000):
        X=A[C[b:b+400000]]; mins=[]
        for j in range(n):
            Y=np.delete(X,j,axis=2); mins.append((-1)**j*np.rint(np.linalg.det(Y.astype(float))).astype(np.int64))
        W=np.stack(mins,1); W=W[np.any(W!=0,axis=1)]; g=np.gcd.reduce(W,axis=1); W=np.unique(W//g[:,None],axis=0); S|=set(map(tuple,W.tolist()))
    out=[]
    for v in S|{tuple(-x for x in v) for v in S}:
        act=[]
        for G in groups:
            o=[sum(a*b for a,b in zip(m,v)) for m in G]; k=min(o); M=[m for m,x in zip(G,o) if x==k]; act+=[tuple(a-b for a,b in zip(M[0],m)) for m in M[1:]]
        if act and np.linalg.matrix_rank(np.array(act))==n-1: out.append(v)
    return out,len(N)
def study(name,P,k,U_,F_,ix,nu,damped=False,cache={}):
    key=(str(U_),damped)
    if key not in cache: cache[key]=rays(U_,F_,ix,damped)
    R_,nn=cache[key]; o_=lambda Q,v:min(sum(a*b for a,b in zip(m,v)) for m in exps_(Q,ix)); r=[]
    for v in R_:
        h=o_(U_,v)
        if damped:
            if any(v[q]<0 for q,z in enumerate(ix) if z<2): continue
        elif o_(F_,v)<h: continue
        o=sum(a*b for a,b in zip([nu[i] for i in ix],v))+o_(P,v)-k*h-2*h; r.append((v,h,o))
    ph=[q for q,z in enumerate(ix) if z<2]
    mixed=[x for x in r if min(x[0][q] for q in ph)<0<max(x[0][q] for q in ph)]; h0=[x for x in r if x[1]==0]; crit=[x for x in r if x[2]<=0]
    print(f'{name:22s} rays {len(R_):3d} polar {len(r):3d} | mixed photon signs {len(mixed)} | h=0: {len(h0):2d}, min order {min([x[2] for x in h0],default=None)} | order<=0: {len(crit):2d}, with h=0: {sum(x[1]==0 for x in crit)} | max|h| on order<=0 rays {max([abs(x[1]) for x in crit],default=0)}, on all {max(abs(x[1]) for x in r)}  {"OK" if not mixed and all(x[2]>=1 for x in h0) else "FAIL"}',flush=True)
    return r
if __name__=='__main__':
    al=[a0,a1,a3,a4,a5]; g5=[K0,K1,D3,D4,D5]
    bU=a1+a4; o1U=a0+a3; o1F=a3*a3
    top={'2a':(U,Fn,[0,1,2,3,4]),'2b':(z5(U),z5(Fn),[0,1,2,3])}
    # bare functions
    for g,k,i in [(g,k,i) for g in('2a','2b') for k,i in(('t',0),('p',0),('S',0),('t',1),('p',1),('S',1))]:
        hi,N=common(numer(g,k,i)); P,j=mean(N)
        if g=='2b': assert hi[4]==0; P=z5(P)
        study(f'f{g} '+{'t':'F1','p':'F2','S':'Sigma'}[k]+(' mass ins.' if i else '')+f' {hi}',P,j,*top[g],hi)
    # one loop: variables a0,a3
    def z1(P): return P.compose(a0,A.constant(0),a3,A.constant(0),A.constant(0),dd,ctx=A)
    import functools
    def mean1(N):
        V=o1U;Fq=o1F
        @functools.lru_cache(None)
        def W(m,n):
            if m==n==0: return one,0
            i=0 if m else 2; P,k=W(m-1,n) if m else W(m,n-1); dV=V.derivative(i);dF=Fq.derivative(i);dP=P.derivative(i)
            return -(dP*V*V-P*dV*V*k)+P*(dd*fmpq(1,2)*dV*V+dF*V-Fq*dV),k+2
        parts=[(W(int(e[1]),int(e[3])),dd**int(e[0])*c) for e,c in N.to_dict().items()]; k=max(p[0][1] for p in parts); r=A.constant(0)
        for (P,j),c in parts: r+=P*c*V**(k-j)
        return r,k
    for k,i in [(k,i) for k in 'tpS' for i in (0,1,2)]:
        hi,N=common(numer('1a',k,i)); P,j=mean1(N); study(f'f1 '+{'t':'F1','p':'F2','S':'Sigma'}[k]+f' {i} ins. {hi}',P,j,o1U,o1F,[0,2],hi)
    # soft letters: labels
    for l in((1,1),(1,2),(1,3)): study(f'label J{l}',one,0,o1U,o1F,[0,2],(l[0],0,l[1],0,0))
    study("label delta*J(1,1)  (B')",a0*a3,1,o1U,o1F,[0,2],(1,0,1,0,0))
    for l in((2,1,1),(1,2,1),(1,1,2)): study(f'label J{l}',one,0,*top['2a'],(1,1)+l)
    for l in((2,2),(3,1)): study(f'label J{l} rainbow',one,0,*top['2b'],(1,1)+l+(0,))
    # two-loop sharp constants: exponent a0+a1
    D=parse()
    for key,g,nu in((('j2','f2a'),'2a',(1,1,2,2,2)),(('j2','f2b'),'2b',(1,1,3,2,0)),(('y2','f2a'),'2a',(1,1,1,1,1)),(('y2','f2b'),'2b',(1,1,2,2,0))):
        t={z['name']:z for z in D[key]}['P']; U_,F_,ix=top[g]; B=dict(a0=a0,a1=a1,a3=a3,a4=a4,a5=a5,fmpq=fmpq); V=bU
        Bc=fmpq_mpoly_ctx.get(['r00','r01','r11','y0','y1','K1','d'],Ordering.degrevlex); M=eval(ex(t['M']),dict(zip(['r00','r01','r11','y0','y1','K1','d'],Bc.gens()),fmpq=fmpq)); nm={}
        for v,s in t['vars'].items(): x,y=ex(s).rsplit('/',1); nm[v]=(eval(x,B)*one,eval(y,B)*one)
        vs=['r00','r01','r11','y0','y1','K1']; es=[(list(map(int,e)),c) for e,c in M.to_dict().items()]; isU=[v in nm and nm[v][1]==U_ for v in vs]
        ku=max(sum(e[i] for i in range(6) if isU[i]) for e,c in es); kv=max(sum(e[i] for i in range(6) if not isU[i]) for e,c in es); P=A.constant(0)
        for e,c in es:
            m=dd**e[6]*c;u=ku;w=kv
            for i in range(6):
                if e[i]: m*=nm[vs[i]][0]**e[i]; u-=e[i]*isU[i]; w-=e[i]*(not isU[i])
            P+=m*U_**u*V**w
        # V-power: use a4+a1 as extra polynomial: order of V along v equals min(v_a1,v_a4); divide exactly if possible
        while kv:
            q,m=divmod(P,V)
            if m!=0: break
            P=q; kv-=1
        if kv: print('   (extra V power',kv,'handled by lower bound)')
        # order: P/(U^ku V^kv)
        def st(name,P,k,kv):
            R_,_=rays(U_ if not kv else U_*V,F_,ix,True); r=[]
            for v in R_:
                if v[0]<0 or v[1]<0: continue
                oo=lambda Q:min(sum(a*b for a,b in zip(m,v)) for m in exps_(Q,ix)); h=oo(U_); o=sum(nu[i]*x for i,x in zip(ix,v))+oo(P)-k*h-kv*oo(V)-2*h; r.append((v,h,o))
            h0=[x for x in r if x[1]==0]; crit=[x for x in r if x[2]<=0]
            print(f'{name:22s} rays {len(R_):3d} polar {len(r):3d} | h=0: {len(h0):2d}, min order {min([x[2] for x in h0],default=None)} | order<=0: {len(crit)} with h {[x[1] for x in crit]}  {"OK" if all(x[2]>=1 for x in h0) else "FAIL "+str(h0)}',flush=True)
        st(f'{key} sharp two-loop P',P,ku,kv)
