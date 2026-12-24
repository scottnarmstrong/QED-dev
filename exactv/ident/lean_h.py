"""Lean side of f3h, exact, d symbolic: literal transcription of SetEF3hSharpDefs (origin/he6), every term as {(m1,m2): polynomial}.
m = K: block not contracted (its delta is in b, exponent on shell); F: contracted, on shell (p = true); S: contracted, exp(-photon) (p = false).
Ring O (before the outer mean): w1,x1,w2,x2,D0,D3,e1,e2,d with e_i = delta_i and D0^i D3^j standing for M i j; relation w_i e_i = x_i(1-x_i) (function red).
Ring B (after the outer mean): w1,x1,w2,x2,r,y,e1,e2,d."""
import itertools,sys,time
from flint import fmpq_mpoly_ctx,Ordering,fmpq
import lnum_h
O=fmpq_mpoly_ctx.get(['w1','x1','w2','x2','D0','D3','e1','e2','d'],Ordering.degrevlex); w1,x1,w2,x2,D0,D3,e1,e2,d=O.gens(); o0,o1=O.constant(0),O.constant(1); h=fmpq(1,2)
B=fmpq_mpoly_ctx.get(['w1','x1','w2','x2','r','y','e1','e2','d'],Ordering.degrevlex); Bw1,Bx1,Bw2,Bx2,Br,By,Be1,Be2,Bd=B.gens(); b0,b1=B.constant(0),B.constant(1)
TB=lnum_h.tabs()
def ev(T,sw=False):
    """fhEv on a table, M i j -> D0^i D3^j ; sw: v.swap"""
    r={}
    for t,c in T:
        a,k,b,l,i,j=t
        if sw: a,k,b,l=b,l,a,k
        for n,z in enumerate(c):
            if z: m=(a,k,b,l,i,j,0,0,n); r[m]=r.get(m,0)+z
    return O.from_dict({m:fmpq(z) for m,z in r.items() if z})
top1=lambda T:[t for t in T if t[0][0]==1]; top2=lambda T:[t for t in T if t[0][2]==1]
fhF=lambda x:2+(d**2-4)*x*h; fhRho=lambda x:x*(2-x)*(2+(d-2)*x); fhH=lambda w,x:w*fhF(x)+fhRho(x)
TT,FF=True,False
def numUv(S):
    N=lambda T:ev(T); N_=lambda T:ev(T,True); tN,tA,tAB=TB['N'],TB['A'],TB['AB']; f1,f2,h1,h2=w1*fhF(x1),w2*fhF(x2),fhH(w1,x1),fhH(w2,x2)
    if S=='1': return {(TT,TT):N(tN)}
    if S=='A': return {(TT,TT):h1*N(tA),(FF,TT):N(top1(tN))-f1*N(tA)}
    if S=='B': return {(TT,TT):h2*N_(tA),(TT,FF):N(top2(tN))-f2*N_(tA)}
    return {(TT,TT):h1*h2*N(tAB),(TT,FF):h1*(N(top2(tA))-f2*N(tAB)),(FF,TT):h2*(N_(top2(tA))-f1*N(tAB)),(FF,FF):N(top1(top2(tN)))-f1*N(top2(tA))-f2*N_(top2(tA))+f1*f2*N(tAB)}
def G(q,w,x): return 64*(d-1)*((d**2-4)*w*x-4*(d-2)*w-2*(d-2)*x**3+8*x) if q else -64*(d-1)*(d-2)*w*((d+2)*x-4)
Os=lambda w,x:d*w*h+2*x-x**2
numD=lambda q:G(q,w2,x2)*((1-x1)**2*D3**2+Os(w1,x1)*D3); numAD=lambda q:G(q,w2,x2)*Os(w1,x1)*D3
def momC(P,dl):
    """fhMomC: every D0^i D3^j -> its image"""
    r=o0; parts={}
    for e,c in P.to_dict().items(): parts.setdefault((int(e[4]),int(e[5])),{})[tuple(int(v) if n not in (4,5) else 0 for n,v in enumerate(e))]=c
    for (i,j),q in parts.items():
        t=o0
        if 2*i+j<=2: t=t+D0**i*D3**j
        if 2*i+j<=1: t=t-dl*D0**i*D3**(j+1)
        if 2*i+j==0: t=t+dl**2*h*D0**i*D3**(j+2)
        if t!=0: r=r+O.from_dict(q)*t
    return r
def red(P):
    """normal form modulo w_i e_i = x_i (1 - x_i)"""
    while True:
        r={}; ch=False; ex=o0
        for e,c in P.to_dict().items():
            e=list(map(int,e)); n1,n2=min(e[0],e[6]),min(e[2],e[7])
            if n1 or n2:
                e[0]-=n1;e[6]-=n1;e[2]-=n2;e[7]-=n2; ex=ex+O.from_dict({tuple(e):c})*(x1*(1-x1))**n1*(x2*(1-x2))**n2
            else: r[tuple(e)]=c
        return O.from_dict(r)+ex
swp=lambda P:P.compose(w2,x2,w1,x1,D0,D3,e2,e1,d,ctx=O)
swo=lambda o:{(b,a):swp(P) for (a,b),P in o.items()}
CON={'1':(0,0),'A':(1,0),'B':(0,1),'AB':(1,1)}
def lean_terms():
    """the 16 terms of fhSharp: name -> (sign, object); the factor d - 2 of fhShape is included"""
    T={}
    for S in ('1','A','B','AB'):
        a,b=CON[S]; sg=(-1)**(a+b); n=numUv(S); dl=(0 if a else e1)+(0 if b else e2)
        T[S]=(sg,{('K' if not a else 'F' if p else 'S','K' if not b else 'F' if q else 'S'):(d-2)*P for (p,q),P in n.items()})
        T['C' if S=='1' else 'C'+S]=(-sg,{('F' if p else 'S','F' if q else 'S'):red((d-2)*momC(P,dl if (a,b)!=(1,1) else o0)) for (p,q),P in n.items()})
    fs=lambda q:'F' if q else 'S'
    T['D']=(-1,{('K',fs(q)):(d-2)*numD(q) for q in (TT,FF)}); T['CD']=(1,{('F',fs(q)):red((d-2)*momC(numD(q),e1)) for q in (TT,FF)})
    T['AD']=(1,{('F',fs(q)):(d-2)*numAD(q) for q in (TT,FF)}); T['CAD']=(-1,{('F',fs(q)):(d-2)*momC(numAD(q),o0) for q in (TT,FF)})
    for a,b in (('D','E'),('CD','CE'),('AD','BE'),('CAD','CBE')): T[b]=(T[a][0],swo(T[a][1]))
    return T
def total(T,names=None):
    r={}
    for n,(sg,o) in T.items():
        if names is None or n in names:
            for m,P in o.items(): r[m]=r.get(m,o0)+sg*P
    return {m:red(P) for m,P in r.items() if red(P)!=0}
# ---------- outer Gaussian mean fhMom (literal recursion), as polynomials in r,y,d
MM={}
def gauss(m,n):
    if n%2: return b0
    P=b1*(-1)**(n//2)*Br**(m+n//2)
    for t in range(n//2): P=P*(fmpq(1,2)+t)
    for t in range(m): P=P*(Bd*h+n//2+t)
    return P
def momA(i,j,m,n):
    k=(i,j,m,n)
    if k not in MM:
        if i==0 and j==0: MM[k]=gauss(m,n)
        elif i==0: MM[k]=momA(0,j-1,m+1,n)+2*(1-By)*momA(0,j-1,m,n+1)+(2*By-By**2)*momA(0,j-1,m,n)
        else: MM[k]=momA(i-1,j,m+1,n)-2*By*momA(i-1,j,m,n+1)-By**2*momA(i-1,j,m,n)
    return MM[k]
def mean(P):
    parts={}; r=b0
    for e,c in P.to_dict().items(): e=tuple(map(int,e)); parts.setdefault(e[4:6],{})[e[:4]+(0,0)+e[6:]]=c
    for (i,j),q in parts.items(): r=r+B.from_dict(q)*momA(i,j,0,0)
    return r
nd=lambda P:len({tuple(e)[:-1] for e in P.to_dict()}); dg=lambda P:max((int(e[8]) for e in P.to_dict()),default=0)
if __name__=='__main__':
    t0=time.time(); T=lean_terms(); print('terms',len(T),'nonzero exponent pieces',sum(sum(P!=0 for P in o.values()) for _,o in T.values()))
    for n,(sg,o) in T.items(): print('term %-4s sign %+d'%(n,sg),{''.join(m):(nd(P),len(P),nd(mean(P)),len(mean(P)),dg(mean(P))) for m,P in o.items() if P!=0})
    print('   (monomials without d, terms, the same two after the outer mean, degree in d)')
    A=total(T); print('fhSharp by class:',{''.join(m):(nd(P),len(P),nd(mean(P)),len(mean(P)),dg(mean(P))) for m,P in A.items()},'classes',len(A))
    print('AD = -CAD:',total(T,('AD','CAD'))=={},' BE = -CBE:',total(T,('BE','CBE'))=={},'| symmetric under 1<->2:',swo(A)=={m:P for m,P in A.items()} or {k:red(v) for k,v in swo(A).items()}==A)
    cw=lambda P:sorted({(int(e[4]),int(e[5])) for e in P.to_dict()})
    print('soft weights (D0,D3) in the four C terms:',{n:{''.join(m):cw(P) for m,P in T[n][1].items()} for n in ('C','CA','CB','CAB')}); C=total(T,('C','CA','CB','CAB')); print('in their sum:',{''.join(m):(cw(P),nd(P),len(P)) for m,P in C.items()})
    # fhNum in block variables
    N=lnum_h.load_h(); s=lnum_h; W,x_,Y=[Bw1,Bw2],[Bx1,Bx2],By
    # k2 at fixed k = k1: mean x1(1 - k.. ) : s1 = y, s2 = -x1(y - ...) from hB: digits w1/2,x1,w2/2,x2,r/2,y
    hB=[By,Bx1*(1-By),Bx2*(1-By),Br*h,-(Bx1*Br*h),-(Bx2*Br*h),Bw1*h+Bx1**2*Br*h,Bx1*Bx2*Br*h,Bw2*h+Bx2**2*Br*h,Bd]
    P1=T['1'][1]['K','K']; print('fhNum at hB = (d-2) fhEv fhTabN after the mean, d symbolic:',N.compose(*hB,ctx=B)==mean(P1),'terms',len(mean(P1)))
    import resource; print(round(time.time()-t0,1),'s MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)
