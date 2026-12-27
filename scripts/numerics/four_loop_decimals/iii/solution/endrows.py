"""Rows for the conditions at the ends of the final system. See QED/Quadrature/EndRowTerms.lean.
Functions: 0 = G, 1..49 = F, 50 = K (the integral; only at infinity). z Y' = M(z) Y, singular at z = 0, z = 1 is T = 40 or T = 3/8 (class End).
Y = Phi(z) c and rows Psi(z) of the adjoint system are formal series sum z^m L^j, L = log z; Psi Phi = const, so
(coefficient of z^k L^j in f Y) = l_(k,j)(z) Y(z) with l_(k,j) = g_(k,j) (Psi Phi)^-1 Psi. Low orders exact (all resonances), high orders in balls.
The rows of one k are a chain: l_(k,j) = (-1)^j/j! d^j/dL^j l_(k,0)."""
import sys; from local import R,D,N,Q,pol,AE,ev
from flint import fmpq,fmpq_mat,arb,arb_mat,ctx
from fractions import Fraction
class End:
    """end 'inf': z = 32/(T-8), T = 40 is z = 1. end 'zero': z^2 = u, T = 2y/(1+y), y = 3u/13, T = 3/8 is z = 1.
    All other singular points have |z| >= 4 (inf), |u| >= 13/3 (zero)."""
    def __init__(s,end):
        s.end=end; inf=end=='inf'; s.K=inf; S=R[0]+R[1]+R[4]+R[16]; f=fmpq
        if inf: s.st=1; s.M0=S*(-1); s.lam={q:f(q-8,32) for q in Q}; s.Rm={q:R[q]*(-1) for q in Q}
        else:
            s.st=2; s.M0=R[0]*2; s.lam={q:f(3*(2-q),13*q) for q in Q if q}; s.Rm={q:R[q]*(-2) for q in Q if q}; s.lam['oo']=f(-3,13); s.Rm['oo']=S*2
        s.Ra={q:arb_mat(m) for q,m in s.Rm.items()}
    def g(s,M):
        "z dG/dz = sum_r g_r z^(r-h) F: returns h and the list of 1 x N rows."
        k=D['ak'][0]; e=AE[0]; l=[(j,x) for j,x in enumerate(D['am'][0]) if x]; f=fmpq; dm=max(len(x) for _,x in l)-1
        ser=lambda L: L+[f(0)]*(M-len(L))
        def mul(a,b):
            r=[f(0)]*M
            for i,x in enumerate(a):
                if x!=0:
                    for j in range(M-i):
                        if b[j]!=0: r[i+j]+=x*b[j]
            return r
        def geo(lam): return [lam**i for i in range(M)]
        if s.end=='inf':  # -(T-8) A0, T = (32/z)(1+z/4), T-q = (32/z)(1-lam_q z)
            top=dm+1-sum(e); den=ser([f(1)])
            for q,m in zip(pol,e):
                for _ in range(m): den=mul(den,geo(f(q-8,32)))
            pw=[ser([f(1)])]
            for a in range(dm): pw.append(mul(pw[-1],ser([f(1),f(1,4)])))
            b=[]
            for a in range(dm+1):  # 32^(a+1-sum e) z^(top-(a+1-sum e)) relative to z^-top
                c=a+1-sum(e); x=f(32)**c if c>=0 else f(1)/f(32)**(-c); t=mul(pw[a],den); b.append([f(0)]*(dm-a)+[-x*y for y in t[:M-(dm-a)]])
            h=top
        else:   # 2 u dT/du A0 ; T = 2y/(1+y), T-q = -q (1 - (2-q)/q y)/(1+y)
            Y=f(3,13); inv=geo(-Y); one=ser([f(1),Y]); den=ser([f(1)])
            for q,m in zip(pol,e):
                for _ in range(m if q else 0): den=[x*f(-1,q) for x in mul(mul(den,geo(Y*f(2-q,q))),one)]
            b=[]; e0=e[0]
            for a in range(dm+1):  # T^(a-e0) * 4 y/(1+y)^2
                t=mul(den,mul(inv,inv)); c=a-e0
                for _ in range(abs(c)): t=mul(t,inv if c>0 else one)
                x=4*Y*((2*Y)**c if c>=0 else 1/(2*Y)**(-c)); t=[x*y for y in t]; sh=c+1+(e0-1); b.append([f(0)]*sh+t[:M-sh])
            h=e0-1
        out=[fmpq_mat(1,N) for _ in range(M)]
        for j,x in l:
            for a,v in enumerate(x):
                if v:
                    for r in range(M):
                        if b[a][r]!=0: out[r][0,j-1]=out[r][0,j-1]+b[a][r]*f(v,k)
        if s.st==1: return h,out
        o2=[fmpq_mat(1,N) for _ in range(M)]
        for r in range(0,M,2): o2[r]=out[r//2]
        return 2*h,o2
    def kser(s,M):
        "z K' = kg G + kk K, power series: kg = -(1+5z/16)/(3 (1+z/4)^2), kk = (z/16)/((1+z/4)(1+z/8))"
        f=fmpq; a=[(i+1)*f(-1,4)**i for i in range(M)]; kg=[f(-1,3)*(a[i]+(f(5,16)*a[i-1] if i else 0)) for i in range(M)]
        kk=[f(0)]+[f(1,16)*sum((f(-1,4)**i*f(-1,8)**(m-1-i) for i in range(m)),f(0)) for m in range(1,M)]; return kg,kk
def zero(m): return all(x==0 for x in m.entries())
def add(d,j,m): d[j]=m if j not in d else d[j]+m
def widen(m,P,rows): 
    r,c=m.nrows(),m.ncols(); X=type(m)(P,c) if rows else type(m)(r,P)
    for i in range(r):
        for j in range(c): X[i,j]=m[i,j]
    return X
def solve(A0,force,P,rows):
    """Coefficients y_j with A0 y_j + (j+1) y_(j+1) = force_j (columns), or y_j A0 + ... for rows; new free parameters when A0 is singular."""
    n=A0.nrows(); T=lambda m:m.transpose() if rows else m; f={j:T(widen(m,P,rows)) for j,m in force.items()}; A=T(A0); dr=max(f) if f else -1
    if A.det()!=0:
        Ai=A.inv(); y={}; up=None
        for j in range(dr,-1,-1):
            z=f.get(j,fmpq_mat(n,P))
            if up is not None: z=z-up*(j+1)
            up=Ai*z; y[j]=up
        return {j:T(m) for j,m in y.items() if not zero(m)},P
    X=fmpq_mat(n,n)
    for i in range(n): X[i,i]=1
    nil=0; rk=n
    while True:
        X=X*A; r2=X.rank()
        if r2==rk: break
        rk=r2; nil+=1
    J=dr+nil+1; S=J*n; big=fmpq_mat(S,S+P)
    for j in range(J):
        for i in range(n):
            for l in range(n):
                if A[i,l]!=0: big[j*n+i,j*n+l]=A[i,l]
            if j+1<J: big[j*n+i,(j+1)*n+i]=j+1
        if j in f:
            for i in range(n):
                for l in range(P): big[j*n+i,S+l]=f[j][i,l]
    E,rank=big.rref(); piv=[]; col=0
    for r in range(rank):
        while E[r,col]==0: col+=1
        piv.append(col); col+=1
    assert all(p<S for p in piv); ps=set(piv); free=[c for c in range(S) if c not in ps]; P2=P+len(free); y={j:fmpq_mat(n,P2) for j in range(J)}
    for r,c in enumerate(piv):
        for l in range(P): y[c//n][c%n,l]=E[r,S+l]
        for h,fc in enumerate(free):
            if E[r,fc]!=0: y[c//n][c%n,P+h]=-E[r,fc]
    for h,fc in enumerate(free): y[fc//n][fc%n,P+h]=1
    return {j:T(m) for j,m in y.items() if not zero(m)},P2
def eye(n):
    I=fmpq_mat(n,n)
    for i in range(n): I[i,i]=1
    return I
def scal(e,force,rows=False):
    """y with e y_j + (j+1) y_(j+1) = f_j for scalars rows/columns; for e = 0 the constant is left out."""
    if not force: return {}
    y={}
    if e==0:
        for j,m in force.items(): y[j+1]=m*fmpq(1,j+1)
        return y
    up=None
    for j in range(max(force),-1,-1):
        z=force.get(j)
        if up is not None: z=up*(-(j+1)) if z is None else z-up*(j+1)
        up=z*(fmpq(1)/e); y[j]=up
    return y
class Ser(dict):
    "m -> {j: matrix}: the sum of x^m L^j."
def conv_block(E,F,m,P,U,rows,ex):
    "sum_{r>=1} M_r F_{m-r} for the block of F (columns), or F_{m-r} M_r (rows), by the geometric sums U[q][m]."
    out={}
    for q in E.lam:
        u={}; o=U[q].get(m-E.st,{}); pv=F.get(m-E.st,{})
        for j in set(o)|set(pv):
            z=None
            if j in o: z=widen(o[j],P,rows)
            if j in pv: w=widen(pv[j],P,rows); z=w if z is None else z+w
            u[j]=z*(E.lam[q] if ex else arb(E.lam[q]))
        U[q][m]=u; U[q].pop(m-3*E.st,None); Rq=E.Rm[q] if ex else E.Ra[q]
        for j,z in u.items(): add(out,j,(z*Rq) if rows else (Rq*z))
    return out
def primal(E,m0,m1):
    "Exact Phi: F block, then G and K. Parameters: those of F, the constant of G, the constant of K."
    F=Ser(); P=0; U={q:{} for q in E.lam}; I=eye(N)
    for m in range(m0,m1+1):
        fr=conv_block(E,F,m,P,U,False,True); y,P=solve(I*fmpq(m)-E.M0,fr,P,False)
        if y: F[m]=y
    h,g=E.g(m1-m0+9); G=Ser()
    for m in range(m0-h,m1-h+1):
        f={}
        for r,gr in enumerate(g):
            for j,z in F.get(m+h-r,{}).items(): add(f,j,gr*widen(z,P,False))
        G[m]=scal(fmpq(m),f)
    nr=N+1+(1 if E.K else 0); n=P+1+(1 if E.K else 0); X=Ser()
    def put(m,j,row,mat,c=0):
        d=X.setdefault(m,{})
        if j not in d: d[j]=fmpq_mat(nr,n)
        for a in range(mat.nrows()):
            for b in range(mat.ncols()): d[j][row+a,c+b]=mat[a,b]
    for m,y in F.items():
        for j,z in y.items(): put(m,j,1,z)
    for m,y in G.items():
        for j,z in y.items(): put(m,j,0,z)
    put(0,0,0,fmpq_mat(1,1,[1]),P)
    if E.K:
        K=Ser(); kg,kk=E.kser(m1-m0+4); gm=lambda m,j: fmpq_mat([[X[m][j][0,b] for b in range(n)]]) if m in X and j in X[m] else None
        for m in range(m0-h,m1-h+1):
            f={}
            for r in range(0,m-(m0-h)+1):
                for j in X.get(m-r,{}):
                    a=gm(m-r,j)
                    if not zero(a): add(f,j,a*kg[r])
                for j,z in K.get(m-r,{}).items(): add(f,j,z*kk[r])
            K[m]=scal(fmpq(m),f)
            if m==0:
                z=K[0].get(0,fmpq_mat(1,n)); z[0,n-1]=z[0,n-1]+1; K[0][0]=z
        for m,y in K.items():
            for j,z in y.items(): put(m,j,N+1,z)
    return X,n
def adjoint(E,m1,mex):
    "Psi: x l' = - l M. Rows: l with l_G = 1, l with l_K = 1 (only infinity), then free rows of F. Exact up to order mex, then balls."
    n=N+1+(1 if E.K else 0); h,g=E.g(m1+12); L=m1+h+2
    lK=[fmpq(0)]*L; l0={0:[fmpq(0)]*L,1:[fmpq(0)]*L}
    if E.K:
        lK[0]=fmpq(1)
        kg,kk=E.kser(L)
        for m in range(1,L): lK[m]=-sum((lK[m-r]*kk[r] for r in range(1,m+1)),fmpq(0))/m
        for m in range(L):   # z l0' = - kg lK
            t=-sum((kg[r]*lK[m-r] for r in range(m+1)),fmpq(0))
            if m==0: l0[1][0]=t
            else: l0[0][m]=t/m
    P0=2 if E.K else 1; P=P0; F=Ser(); Fx={}; U={q:{} for q in E.lam}; I=eye(N)
    for m in range(-h,m1+1):
        ex=m<=mex
        if m==mex+1:
            Fx=dict(F)
            for a in list(F): F[a]={j:(arb_mat(widen(z,P,True)) if a>=m-E.st else widen(z,P,True)) for j,z in F[a].items()}
            for q in U: U[q]={a:{j:arb_mat(widen(z,P,True)) for j,z in y.items()} for a,y in U[q].items()}
        fr={j:z*(-1) for j,z in conv_block(E,F,m,P,U,True,ex).items()}
        for j in (0,1):   # minus l0 g x^-h
            z=fmpq_mat(P,N); nz=False
            if j==0 and m+h<len(g): 
                for b in range(N): z[0,b]=-g[m+h][0,b]
                nz=True
            if E.K:
                for r in range(0,m+h+1):
                    c=l0[j][m+h-r]
                    if c!=0 and r<len(g):
                        for b in range(N):
                            if g[r][0,b]!=0: z[1,b]=z[1,b]-c*g[r][0,b]; nz=True
            if nz and not zero(z): add(fr,j,z if ex else arb_mat(z))
        if ex: y,P=solve(I*fmpq(m)+E.M0,fr,P,True)
        else:
            Ai=arb_mat((I*fmpq(m)+E.M0).inv()); y={}; up=None
            for j in range(max(fr),-1,-1):
                z=fr.get(j)
                if up is not None: z=up*(-(j+1)) if z is None else z-up*(j+1)
                up=z*Ai; y[j]=up
        if y: F[m]=y
    F.update(Fx); X=Ser()
    for m in range(-h,m1+1):
        ex=m<=mex; d={}
        for j in set(F.get(m,{}))|{0,1}:
            z=fmpq_mat(P,n) if ex else arb_mat(P,n); nz=False
            if j in F.get(m,{}):
                f=F[m][j]; nz=True
                for a in range(f.nrows()):
                    for b in range(N): z[a,b+1]=f[a,b]
            if m==0 and j==0: z[0,0]=1; nz=True
            if E.K and 0<=m:
                if j==0 and lK[m]!=0: z[1,N+1]=lK[m] if ex else arb(lK[m]); nz=True
                if j<2 and l0[j][m]!=0: z[1,0]=l0[j][m] if ex else arb(l0[j][m]); nz=True
            if nz: d[j]=z
        if d: X[m]=d
    return X,P,h
def rows(E,which,kmax,m1,mex):
    "Rows l_(k,j) = c_(k,j) Psi for f = e_which: {(k,j): c}, Psi, and the pole order."
    X,n=primal(E,-1 if E.end=='inf' else 0,kmax+8); Psi,P,h=adjoint(E,m1,mex); assert P==n,(P,n)
    chk={}
    for m,y in Psi.items():
        if -m in X and m<=mex:
            for j,z in y.items():
                for j2,w in X[-m].items(): add(chk,j+j2,widen(z,P,True)*w)
    C=chk.pop(0); assert all(zero(z) for z in chk.values()),'pairing not constant'; Ci=C.inv(); out={}
    for m in sorted(X):
        if m<=kmax:
            for j,z in X[m].items():
                r=fmpq_mat([[z[which,b] for b in range(n)]])
                if not zero(r): out[m,j]=r*Ci
    return out,Psi,h,n
