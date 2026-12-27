"""The series solution at an end point, exact over Q.  usage: end_series.py AT NMAX   Writes S_exact_AT.pkl."""
import pickle,sys,time
from fractions import Fraction as Fr
at=int(sys.argv[1]);NM=int(sys.argv[2]);src=open('end_lattice.py').read();sys.argv=['x',str(at),str(NM)];exec(src[:src.index("tr=lambda f")])
t0=time.time();d=pickle.load(open('ends_%dL.pkl'%at,'rb'));fq=lambda z:fmpq(Fr(z).numerator,Fr(z).denominator);mk_=lambda L:fmpq_mat(n,n,[fq(z) for z in L])
TB=[mk_(m) for m in d['TB']];Rk=[mk_(m) for m in d['R'][:NM]];Pk=[mk_(m) for m in d['P']];Nk=[mk_(m) for m in d['N']];S=d['S'];ev=[Fr(z) for z in d['ev']];Lam0=mk_(d['Lam']);Ti=mk_(d['Ti']);sh=d['sh'];O=fmpq_mat(n,n)
nil=fmpq_mat(n,n,[Nk[0][i,j]-(fq(ev[i]) if i==j else 0) for i in range(n) for j in range(n)])
for k in range(len(Pk),NM):
    rhs=O
    for a in range(k):
        rhs=rhs-Pk[a]*Rk[k-a]
        if a and k-a<len(Nk):rhs=rhs+Nk[k-a]*Pk[a]
    f=lambda m:fmpq_mat(n,n,[m[i,j]/fq(k+ev[j]-ev[i]) for i in range(n) for j in range(n)]);cur=f(rhs);P=cur
    for _ in range(80):
        cur=f(nil*cur-cur*nil)
        if cur==O:break
        P=P+cur
    Pk.append(P)
Sk=[]
for k in range(NM):
    t=O
    for a in range(max(0,k-len(TB)+1),k+1):t=t+Pk[a]*TB[k-a]
    Sk.append(t)
hb=lambda m:max(max(abs(int(z.p)).bit_length(),int(z.q).bit_length()) for z in m.entries())
print('at u=%d'%at,'S_k exact to order',NM,'bits at',{k:hb(Sk[k]) for k in range(13,NM,6)},round(time.time()-t0),'s',flush=True)
# row: exponents of r*x-measure: r(x)=x^(2S-sh) sum q_k x^k (x^-S rows), r S^-1 = sum qt_k x^(k-sh+2S-1)
qmin={}
qs=[]
for part in (0,1):
    q=[fmpq_mat(1,n,[fq(d['RC'][part][a][k]) for a in range(n)])*Ti for k in range(30)]
    for k in range(30):
        t=q[k]
        for a in range(1,k+1):
            if a<NM:t=t-q[k-a]*Pk[a]
        q[k]=t
    qs.append(q);ex=[(Fr(k-sh+2*S-1)+ev[i],i) for k in range(30) for i in range(n) if q[k][0,i]!=0]
    print('  row, part',('without L','with L')[part],': lowest power',min(ex)[0],'log power up to nilpotency')
    qmin[part]=min(ex)[0]
Q_=-min(qmin.values());bad=sorted({e for part in (0,1) for e in [Fr(k-sh+2*S-1)+ev[i] for k in range(30) for i in range(n) if qs[part][k][0,i]!=0] if e<=-1});print('  pole order q =',Q_,' singular exponents',[str(b) for b in bad])
# order of the residual for truncation N: rho(x)=x^-Lam (x S'+S A-Lam S) S^-1 x^Lam. S^-1 series exact: S^-1 = x^S (sum S_k x^k)^-1 has order >= 0
Ak=[fmpq_mat(n,n,[A_[k] if A_ is not None and A_.degree()>=k else fmpq(0) for i in range(n) for j in range(n) for A_ in [None if (i,j) not in E else mk(E[i,j][1]*fmpq_poly([0]*(E[i,j][0]+SH)+[1]),0,NM+14)]]) for k in range(NM+12)]
# inverse of S via left inverse series: solve U*Shat=1 with Shat=sum S_k x^k (singular at 0): U = x^-S * W, W from adj; get W_k by exact linear algebra using the lattice: columns Z=S^-1 Y : use R-system instead -> valuation from ODE x U' = A U - U Lam(x), leading by polynomial division
def inv_series(M_):   # inverse of a matrix Laurent series sum M_k x^k, returns (pole, list)
    rows=[[fmpq_poly([M_[k][i,j] for k in range(NM)]) for j in range(n)]+[fmpq_poly([int(i==j)]) for j in range(n)] for i in range(n)]
    m=NM;piv=[None]*n;used=[]
    left=list(range(n));tr_=lambda f:mk(f,0,m)
    for _ in range(n):
        v,i,j=min((val(rows[i][j]),i,j) for i in left for j in range(n) if piv[j] is None and rows[i][j]!=0)
        ui=iser(mk(rows[i][j],v,m),m);rows[i]=[tr_(f*ui) if f!=0 else f for f in rows[i]];piv[j]=(v,i);left.remove(i)
        for t in left:
            if rows[t][j]!=0:c=mk(rows[t][j],v,m);rows[t]=[tr_(a-c*b) if b!=0 else a for a,b in zip(rows[t],rows[i])]
        used.append((j,v,i))
    res=[None]*n
    for j,v,i in reversed(used):              # x^v z_j + sum_{later j'} r_ij' z_j' = rhs ; z over Laurent, common shift x^V
        res[j]=(v,i)
    V=sum(0 for _ in ());V=max(v for _,v,_ in used)*1
    Vt=0
    # back substitution with common pole Vt accumulated
    z={}
    for j,v,i in reversed(used):
        acc=[(0,rows[i][n+c]) for c in range(n)]
        o=[]
        for c in range(n):
            f=rows[i][n+c]*fmpq_poly([0]*40+[1])
            for j2 in z:
                if rows[i][j2]!=0:f=f-rows[i][j2]*z[j2][c]
            o.append(f)
        z[j]=[mk(f,v,m+40) if f!=0 else f for f in o]
        for f in o:
            if f!=0:assert val(f)>=v
    p=min(val(z[j][c]) for j in range(n) for c in range(n) if z[j][c]!=0)-40
    return p,[fmpq_mat(n,n,[z[i][j][k+40+p] if z[i][j].degree()>=k+40+p else fmpq(0) for i in range(n) for j in range(n)]) for k in range(10)]
p,Uk=inv_series(Sk);print('  S^-1 = x^(S+p)(U_0+U_1 x+..): lowest order',S+p,'  (0 or more: regular)',round(time.time()-t0),'s',flush=True)
tab=[]
for N in range(10,NM-8):
    # residual orders k=N..N+8 of x^(k-S-SH)
    rk=[]
    for k in range(N,N+9):
        t=O
        for a in range(min(k+1,N)):t=t+Sk[a]*Ak[k-a]
        if 0<=k-SH<N:t=t+Sk[k-SH]*fmpq(k-SH-S)
        if k>=SH:
            for a in range(len(Nk)):
                if 0<=k-SH-a<N:t=t-Nk[a]*Sk[k-SH-a]
        rk.append(t)
    lo=None
    for tot in range(0,9):
        m=O
        for a in range(tot+1):m=m+rk[a]*Uk[tot-a]
        e0=N+tot-S-SH+S+p
        for i in range(n):
            for j in range(n):
                if m[i,j]!=0:
                    v=Fr(e0)-ev[i]+ev[j];lo=v if lo is None or v<lo else lo
    tab.append((N,lo))
print('  mu for truncation N (exact lowest power of x*H, without logarithms):',[(N,str(l)) for N,l in tab])
ok=[N for N,l in tab if Q_<l+1-Fr(1,2)];print('  condition q < mu+1 (with 1/2 reserved for logarithms) first holds for N =',ok[0] if ok else None,'; with 14 orders:',dict(tab).get(14),round(time.time()-t0),'s')
pickle.dump(dict(Sk=[[str(z) for z in m.entries()] for m in Sk],ev=d['ev'],S=S,Lam=d['Lam'],Q=str(Q_)),open('S_exact_%d.pkl'%at,'wb'))
