"""The approximate solution at an end: V_i = 2^-p sum_(m,j) v_(i,m,j) x^m log^j, integers; the exact residual; the bound rho in units of the weights.
usage: sol.py end p M [write]"""
import sys; 
from high import *
import low as lw, math
from flint import fmpz_poly
from place import STORE as SP
fq=lambda s: fmpq(*map(int,(s.split('/')+['1'])[:2]))
def solution(end,p,M):
    L_=pickle.load(open(H+f'lat_{end}.pkl','rb')); FT=pickle.load(open(H+f'fit_{end}.pkl','rb')); mu=L_['mu']; e,U,P,nr,pw,h,f=low(end,mu)
    B=fmpq_mat([[fq(x) for x in r] for r in L_['B']]); T=fmpq_mat([[fq(x) for x in r] for r in L_['T']]); BT=B*T; c=BT.ncols()
    B1=fmpq_mat([[fq(x) for x in r] for r in FT['B']]); th=arb_mat([[arb(x)] for x in FT['th']]); par=arb_mat(B1)*th   # parameters of primal, true
    # coordinates in the lattice: BT t = par; B has a unit matrix in the free columns
    free=[next(i for i in range(P) if B[i,q]==1 and all(B[i,k]==0 for k in range(c) if k!=q)) for q in range(c)]
    t=arb_mat(T.inv())*arb_mat([[par[i,0]] for i in free]); ti=[int((x*arb(2)**p).mid().floor().unique_fmpz()) for x in t.entries()]
    say('largest lattice coordinate bits',max(map(abs,ti)).bit_length()-p, 'distance of the parameters from the subspace %.1e'%max(float(abs(x.mid())) for x in (arb_mat(BT)*t-par).entries()))
    tv=fmpq_mat([[x] for x in ti]); pv=BT*tv; Lo={}      # low orders, integers in units 2^-p
    for (m,j),d in U.items():
        for i,r in d.items():
            v=(fmpq_mat([r])*pv)[0,0]
            if v!=0: assert m>=0 and v.q==1; Lo.setdefault((m,j),{})[i]=int(v.p)
    F0={m:{} for m in range(mu)}
    for (m,j),d in Lo.items():
        x=arb_mat(N,1)
        for i,v in d.items():
            if 1<=i<=N: x[i-1,0]=arb(v)
        F0[m][j]=x
    g=lambda i: arb_mat([[arb(Lo.get((h,0),{}).get(i,0))]])
    W=extend(e,h,F0,g(0),g(50),M,1); V=[[{} for _ in range(nr)] for _ in range(8)]; err=0
    for m,y in W.items():
        for j,z in y.items():
            for i in range(nr):
                if m<mu: v=Lo.get((m,j),{}).get(i,0); err=max(err,float(abs(z[i,0]-v).mid()))
                elif m<M: v=int((z[i,0]+arb(.5)).mid().floor().unique_fmpz())
                else: v=0
                if v: V[j][i][m]=v
    say('low orders: largest difference between the recursion and the exact integers %.1e'%err)
    J=max(j for j in range(8) if any(V[j]))+1
    lst=lambda d: [d.get(m,0) for m in range(max(d)+1)] if d else []
    return dict(end=end,p=p,mu=mu,nr=nr,h=h,f=f,J=J,V=[[lst(V[j][i]) for i in range(nr)] for j in range(J)])
def residual(S,C):
    """E (x V_j' + (j+1) V_(j+1)) - sum cof_i N_il V_(j,l), exact"""
    n=S['nr']; J=S['J']; E=fmpz_poly(C['E']); R=[]; V=[[fmpz_poly(v) for v in r] for r in S['V']]+[[fmpz_poly([])]*n]; x=fmpz_poly([0,1])
    for j in range(J):
        r=[]
        for i,(d,e) in enumerate(C['rows']):
            s=E*(x*V[j][i].derivative()+(j+1)*V[j+1][i]); c=fmpz_poly(C['cof'][i])
            q=fmpz_poly([])
            for l,y in e.items(): q+=fmpz_poly(y)*V[j][l]
            r.append((s-c*q).coeffs())
        R.append(r)
    return R
lgf=lambda x: (math.log2(x.numerator)-math.log2(x.denominator)) if x>0 else -9999
def bounds(S,C,R):
    n=S['nr']; J=S['J']; mu=S['mu']; e=[0]*n; L=0
    for r in R:
        for i,c in enumerate(r):
            assert not any(int(x) for x in c[:mu]),(i,[k for k in range(mu) if k<len(c) and c[k]!=0]); L=max(L,len(c)); e[i]=max([e[i]]+[abs(int(x)).bit_length() for x in c])
    num=max(L-mu,0); LF=2**J*math.factorial(J-1); rho=[Fraction(LF*num*2**e[i]*2**40,C['v']*2**S['p']*C['w'][i]) if e[i] else Fraction(0) for i in range(n)]
    return e,num,rho
