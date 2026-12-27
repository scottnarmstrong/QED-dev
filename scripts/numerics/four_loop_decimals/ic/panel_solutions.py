"""Approximate solutions of the system on all panels in high precision.  Usage: panel_solutions.py PRECISION; writes solutions.pkl."""
import sys
from gauged_system import *
from flint import fmpq,fmpz,fmpq_poly,fmpz_poly,fmpq_mat,fmpz_mat
import time
p_=int(sys.argv[1]); GU=140; Wp=p_+GU; ONE=1<<Wp; mp.prec=Wp+60; CO=FF+CF; nF=len(FF); I={f:i for i,f in enumerate(CO)}; KL=6
B0,S0,A0=pickle.load(open('origin.pkl','rb')); A,A1=pickle.load(open('gauged.pkl','rb'))
fp=lambda e:fmpq_poly([fmpq(int(c.p),int(c.q)) for c in reversed(sp.Poly(sp.expand(e),x).all_coeffs())])
def nd(e): a,b=sp.fraction(sp.cancel(e)); return fp(a),fp(b)
def system(Am,sub,scale):
    """D dY/dX = sum N Y, integer polynomials ; sub: x as polynomial of X, scale=dx/dX"""
    Q={}
    for k,e in Am.items(): a,b=nd(e); a=a(sub)*scale; b=b(sub); g=a.gcd(b); Q[k]=(a/g if g.degree()>=0 else a,b/g)
    D=fmpq_poly([1])
    for a,b in Q.values(): g=D.gcd(b); D=D*(b/g)
    N={k:a*(D/b) for k,(a,b) in Q.items()}; import math
    den=1
    for f in [D]+list(N.values()): den=math.lcm(den,int(f.denom()))
    Z=lambda f:[int(c*den) for c in f.coeffs()]
    D=Z(D); N={k:Z(f) for k,f in N.items()}; g=0
    for f in [D]+list(N.values()):
        for c in f: g=math.gcd(g,c)
    s=1 if next(c for c in D if c)>0 else -1
    return [s*c//g for c in D],{(I[a],I[b]):[s*c//g for c in f] for (a,b),f in N.items()}
fx=lambda v:int(mp.nint(v*ONE)); cst=[ONE,fx(2*log(2)),fx(7*zeta(3))]
rd=lambda a,b:(2*a+b)//(2*b)
def taylor(D,N,y0,n):
    """regular: coefficients (fixed point) of the 20 functions"""
    Y=[[v] for v in y0]
    for i in range(n-1):
        r=[0]*20
        for (a,b),c in N.items():
            yb=Y[b]; r[a]+=sum(c[m]*yb[i-m] for m in range(min(i,len(c)-1)+1) if c[m])
        for a in range(20): r[a]-=sum(D[m]*(i+1-m)*Y[a][i+1-m] for m in range(1,min(i,len(D)-1)+1))
        for a in range(20): Y[a].append(rd(r[a],D[0]*(i+1)))
    return Y
def lusolve(M,r):
    s=fmpq_mat(M).solve(fmpq_mat([[v] for v in r])); return [s[i,0] for i in range(len(r))]
def sing0(D,N,n):
    """x=0 panel: Y(0)=0 for the 17 functions; (i D1 - N0) y_i = rhs"""
    assert D[0]==0 and D[1]!=0; N0=[[0]*nF for _ in range(nF)]
    for (a,b),c in N.items():
        if b<nF: N0[a][b]=c[0]
        else: assert c[0]==0
    Y=[[0] for _ in range(nF)]+[[c] for c in cst]
    for i in range(1,n):
        r=[0]*nF
        for (a,b),c in N.items():
            yb=Y[b]; r[a]+=sum(c[m]*yb[i-m] for m in range(1,min(i,len(c)-1)+1) if c[m] and i-m<len(yb))
        for a in range(nF): r[a]-=sum(D[m]*(i+1-m)*Y[a][i+1-m] for m in range(2,min(i,len(D)-1)+1))
        M=[[(i*D[1] if a==b else 0)-N0[a][b] for b in range(nF)] for a in range(nF)]; s=lusolve(M,r)
        for a in range(nF): Y[a].append(rd(int(s[a].p),int(s[a].q)))
        for a in range(nF,20): Y[a].append(0)
    return Y
def sing1(D,N,n,yb):
    """last panel: Y = sum_k (log X)^k p_k(X); returns P[k][function] ; the value at X=1 is yb"""
    assert D[0]==0; d1=D[1]; K1=KL+1; N0=fmpq_mat(nF,nF)
    for (a,b),c in N.items():
        if b<nF: N0[a,b]=fmpq(c[0],d1)
        else: assert c[0]==0
    npar=nF; cols=npar+3; C=[]   # C[i][k] = nF x cols matrix, exact for i<=2, fixed point afterwards ; columns: parameters, then 1,j,z
    def rhs(i,k,ex):
        r=[[0]*cols for _ in range(nF)]
        for (a,b),c in N.items():
            for m in range(1,min(i,len(c)-1)+1):
                if not c[m]: continue
                if b<nF:
                    M=C[i-m][k]
                    if M is None: continue
                    for s in range(cols):
                        if M[b][s]: r[a][s]+=c[m]*M[b][s]
                elif i==m and k==0: r[a][npar+b-nF]+=c[m]*(1 if ex else ONE)
        for m in range(2,min(i+1,len(D)-1)+1):   # D_m (i+1-m) y_{i+1-m,k} + (k+1) D_m y_{i+1-m,k+1}
            j=i+1-m
            if j<0: continue
            for kk,f in ((k,j),(k+1,k+1)):
                if kk<K1 and f and C[j][kk] is not None:
                    M=C[j][kk]
                    for a in range(nF):
                        for s in range(cols):
                            if M[a][s]: r[a][s]-=D[m]*f*M[a][s]
        return r
    used=0
    for i in range(3):
        R=[rhs(i,k,True) for k in range(K1)]; n1=nF*K1; M=fmpq_mat(n1,n1+cols)
        for k in range(K1):
            for a in range(nF):
                M[k*nF+a,k*nF+a]=fmpq(i)
                if k+1<K1: M[k*nF+a,(k+1)*nF+a]=fmpq(k+1)
                for s in range(cols): M[k*nF+a,n1+s]=fmpq(R[k][a][s])/d1
            for a in range(nF):
                for b in range(nF): M[k*nF+a,k*nF+b]-=N0[a,b]
        # constrain: columns; solve by rref, free unknowns become new parameters
        E,rk=M.rref(); piv=[]; c=0
        for q_ in range(rk):
            while E[q_,c]==0: c+=1
            piv.append(c); c+=1
        # rows with pivot in the right part are constraints on old parameters: must not occur
        assert all(c<n1 for c in piv),('no solution with these log powers',i)
        free=[c for c in range(n1) if c not in piv]; sol=[[fmpq(0)]*cols for _ in range(n1)]
        for q_,c in enumerate(piv):
            for s in range(cols): sol[c][s]=E[q_,n1+s]
            for g,fc in enumerate(free): sol[c][used+g]+=-E[q_,fc]
        for g,fc in enumerate(free): sol[fc][used+g]+=1
        used+=len(free); C.append([sol[k*nF:(k+1)*nF] for k in range(K1)]); print('   exponent',i,'free parameters',len(free),'used',used,flush=True)
    assert used==nF
    C=[[[[rd(int(v.p)*ONE,int(v.q)) for v in r] for r in M] for M in c] for c in C]
    for i in range(3,n):
        inv_=(fmpq_mat(nF,nF)+fmpq_mat([[fmpq(i) if a==b else fmpq(0) for b in range(nF)] for a in range(nF)])-N0).inv(); den=1
        import math
        for a in range(nF):
            for b in range(nF): den=math.lcm(den,int(inv_[a,b].q))
        J=[[int(inv_[a,b]*den) for b in range(nF)] for a in range(nF)]; cur=[None]*K1
        for k in range(K1-1,-1,-1):
            r=rhs(i,k,False)
            if k+1<K1:
                for a in range(nF):
                    for s in range(cols): r[a][s]-=(k+1)*d1*cur[k+1][a][s]
            cur[k]=[[rd(sum(J[a][b]*r[b][s] for b in range(nF) if J[a][b]),den*d1) for s in range(cols)] for a in range(nF)]
        C.append(cur)
    # match at X=1: sum_i C[i][0] (par, 1, j, z) = yb ; the matrix is known to Wp bits
    T=[[sum(C[i][0][a][s] for i in range(n)) for s in range(cols)] for a in range(nF)]; M=matrix(nF,nF); v=matrix(nF,1); cc=[mpf(1),mpf(cst[1])/ONE,mpf(cst[2])/ONE]
    for a in range(nF):
        for s in range(nF): M[a,s]=mpf(T[a][s])/ONE
        v[a]=mpf(yb[a])/ONE-sum(mpf(T[a][nF+s])/ONE*cc[s] for s in range(3))
    par=lu_solve(M,v); pv=[fx(par[a]) for a in range(nF)]+cst
    return [[[sum(C[i][k][a][s]*pv[s] for s in range(cols))>>Wp for i in range(n)] for a in range(nF)] for k in range(K1)],[mpf(q_)/ONE for q_ in pv]
val=lambda c,X: sum(v*X**i for i,v in enumerate(c))
def horner(c,X):  # X rational num/den power of two or +-1 , fixed point
    r=0
    for v in reversed(c): r=int(r*X)+v
    return r
def linmap(T,sh,y,x0):
    """gauge: new = T y + shift*const at x0 (rational)"""
    r=[]
    for f in FF:
        s=sp.Rational(0); acc=0
        for g in FF:
            if (f,g) in T:
                c=sp.Rational(sp.sympify(T[f,g]).subs(x,x0)); acc+=rd(int(c.p)*y[I[g]],int(c.q))
        for l,g in enumerate(CF):
            if (f,g) in sh:
                c=sp.Rational(sp.sympify(sh[f,g]).subs(x,x0)); acc+=rd(int(c.p)*cst[l],int(c.q))
        r.append(acc)
    return r
if __name__=='__main__':
    t0=time.time(); out=[]; H=sp.Rational(1,2)
    D,N=system(B0,fmpq_poly([0,fmpq(1,2)]),fmpq(1,2)); nb=max(abs(c) for f in [D]+list(N.values()) for c in f).bit_length(); n0=int((p_+15)/1.0)+6
    print('panel 0: nonzeros',len(N),'bits',nb,'deg D',len(D)-1,'terms',n0,flush=True); Y=sing0(D,N,n0+GU); y=[horner(c,1) for c in Y]; out.append(dict(kind='x=0',c=0,r=H,D=D,N=N,P=Y,n=n0))
    print('   V(1/2)',nstr(mpf(y[I['V']])/ONE,40),'W',nstr(mpf(y[I['W']])/ONE,20),round(time.time()-t0,1),'s',flush=True)
    # back to the functions of the regular panels: y = Kx-gauge
    TT={}; SH={}; G0={k:(1 if k in('n2','n1','nl','v0','v1','f','s','b0','e') else 0) for k in Fn}; h_=H; Kh=sp.Rational(h_**2,1-h_)
    orig=[]
    for f in FF:
        v=mpf(y[I[f]])/ONE
        if f in Fn:
            v=v*mpf(1)/16
            for l,g in enumerate(CF):
                if (f,g) in S0: c=sp.Rational(S0[f,g].subs(x,h_)); v+=mpf(c.p)/c.q*mpf(cst[l])/ONE
            if G0[f]: v*=mpf(Kh.p)/Kh.q
            if f=='e': v+=mpf(cst[1])/ONE/2
        orig.append(fx(v))
    y=linmap(T1,{},orig,h_)
    NP=5
    for k in range(1,NP+1):
        a=1-sp.Rational(1,2**k); b=1-sp.Rational(1,2**(k+1)); c=(a+b)/2; r=(b-a)/2; D,N=system(A1,fmpq_poly([fmpq(int(c.p),int(c.q)),fmpq(int(r.p),int(r.q))]),fmpq(int(r.p),int(r.q))); nb=max(abs(z_) for f in [D]+list(N.values()) for z_ in f).bit_length(); n1=int((p_+15)/1.585)+6; big=int((p_+GU)/1.5)+6
        # value at X=-1 is y: Taylor about X=0 needs the value there: propagate by linear solve: fundamental matrix from the centre
        F=[]
        for s in range(nF+1):
            e_=[ONE if (i==s) else 0 for i in range(nF)]+(cst if s==nF else [0,0,0]); F.append([horner(q_,-1) for q_ in taylor(D,N,e_,big)][:nF])
        M=matrix(nF,nF); v=matrix(nF,1)
        for i in range(nF):
            for s in range(nF): M[i,s]=mpf(F[s][i])/ONE
            v[i]=mpf(y[i]-F[nF][i])/ONE
        s_=lu_solve(M,v); Y=taylor(D,N,[fx(s_[i]) for i in range(nF)]+cst,big); chk=max(abs(horner(Y[i],-1)-y[i]) for i in range(nF)); y=[horner(q_,1) for q_ in Y]
        out.append(dict(kind='regular',c=c,r=r,D=D,N=N,P=Y,n=n1)); print(f'panel {k}: [{a},{b}] nonzeros',len(N),'bits',nb,'deg D',len(D)-1,'terms',n1,'matching error 2^',chk.bit_length()-Wp,' V',nstr(mpf(y[I['V']])/ONE,40),'max coefficient',nstr(mpf(max(abs(q_) for f in Y for q_ in f))/ONE,5),round(time.time()-t0,1),'s',flush=True)
    b=sp.Rational(1,2**(NP+1)); fb=fmpq(int(b.p),int(b.q)); D,N=system(A1,fmpq_poly([1,-fb]),-fb); nb=max(abs(c) for f in [D]+list(N.values()) for c in f).bit_length(); n2=int((p_+15)/2.19)+8
    print('panel',NP+1,': t in (0,',b,'] nonzeros',len(N),'bits',nb,'terms',n2,flush=True); PL,par=sing1(D,N,int((p_+GU)/2.19)+8,y[:nF])
    lg=[k for k in range(KL+1) if any(abs(v)>>(GU//2) for f in PL[k] for v in f)]; print('   powers of log X that occur',lg,'by function',{FF[a]:max([k for k in lg if any(abs(v)>>(GU//2) for v in PL[k][a])],default=0) for a in range(nF)})
    out.append(dict(kind='x=1',c=1,r=b,D=D,N=N,P=[f for k in lg for f in PL[k]]+[[c] for c in cst],n=n2,logs=len(lg)))
    V1=mpf(PL[0][I['V']][0])/ONE; W1=mpf(PL[0][I['W']][0])/ONE; Vt=V1+mp.pi**2*W1; print('V(1)',nstr(V1,45),'W(1)',nstr(W1,45)); print('coefficientIc = V + pi^2 W =',nstr(Vt,60))
    pickle.dump(dict(p=p_,GU=GU,panels=[{k:(v if k not in('c','r') else str(v)) for k,v in o.items()} for o in out]),open('solutions.pkl','wb'))
