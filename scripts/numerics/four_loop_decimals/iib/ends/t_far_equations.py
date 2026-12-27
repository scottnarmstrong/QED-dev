"""The equations which fix the solution at t = infinity.  usage: t_far_equations.py T   Writes normal16_AT.pkl and far_eq_T.json."""
import sys,pickle,json
from fractions import Fraction as F
from flint import fmpq,fmpq_mat,fmpq_poly
C_='';T=int(sys.argv[1]);n=16;fq=lambda z:fmpq(F(z).numerator,F(z).denominator);fr=lambda z:F(int(z.p),int(z.q))
prog=open('end_normal_form.py').read().split("if __name__")[0].replace("n=54","n=16").replace("open(D_+'S_exact_%d.pkl'%at,'rb')","open(D_+'nf16_%d.pkl'%at,'rb')");exec(prog)
for at in (0,1):
    ev,C,Ci,L,ok,tri,m=run(at,True);assert ok and tri
    pickle.dump(dict(at=at,ev=[str(z) for z in ev],C=[[str(fr(C[i,j])) for j in range(n)] for i in range(n)],L=[[str(fr(L[i,j])) for j in range(n)] for i in range(n)],nil=m),open(C_+'normal16_%d.pkl'%at,'wb'))
    print('AT',at,'exponents',[str(z) for z in ev],'entries of L',sum(z!=0 for z in L.entries()),'nilpotency',m,'L:',[(i,j,str(L[i,j])) for i in range(n) for j in range(n) if L[i,j]!=0],flush=True)
ev,C,Ci,L,ok,tri,m=run(0,True);d=pickle.load(open(C_+'nf16_0.pkl','rb'));p=d['S'];NM=len(d['Sk']);e=[int(z) for z in ev]
Sk=[fmpq_mat(n,n,[fq(z) for z in x]) for x in d['Sk']];O=fmpq_mat(n,n)
ends=open('end_lattice.py').read();src=open('end_series.py').read();X=fmpq_poly([0,1]);val=lambda f:next(i for i in range(f.degree()+1) if f[i]!=0);mk=lambda f,a,m:fmpq_poly([f[i] for i in range(a,min(m+a,f.degree()+1))])
exec(ends[ends.index("def iser"):ends.index("def ser")]);exec(src[src.index("def inv_series"):src.index("p,Uk=inv_series(Sk)")].replace("range(10)]","range(NM)]"))
pp,Uk=inv_series(Sk);assert pp+p>=0;Uk=([O]*(pp+p)+Uk)[:12]                    # S U = x^p in old rows
U=[[[F(0)]*n for _ in range(n)] for _ in range(8)]                               # U C(x)^-1 , C(x)^-1_lj = Ci_lj x^(e_l-e_j)
for k in range(8):
    for l in range(n):
        for j in range(n):
            if Ci[l,j]!=0:
                s=e[l]-e[j]
                if 0<=k-s:
                    for i in range(n):
                        if Uk[k-s][i,l]!=0:U[k][i][j]+=fr(Uk[k-s][i,l]*Ci[l,j])
q=[[[U[t][i][j]*F(T)**(p-t) for j in range(n)] for t in range(5)] for i in range(n)]   # q i t j , g1 = 5
Ly=[[fr(L[i,j])*F(T)**(e[j]-e[i]) if L[i,j]!=0 else F(0) for j in range(n)] for i in range(n)]
mul=lambda A,B:[[sum((A[i][l]*B[l][j] for l in range(n) if A[i][l] and B[l][j]),F(0)) for j in range(n)] for i in range(n)]
Q=[[[F(int(i==j)) for j in range(n)] for i in range(n)]]
for r in range(1,m):Q.append(mul(Q[-1],Ly))
assert not any(any(r) for r in mul(Q[-1],Ly))
from math import factorial
def equation(i0,a,k):return [sum((q[i0][a-e[i]][i]*Q[k][i][j] for i in range(n) if 0<=a-e[i]<5),F(0))/factorial(k) for j in range(n)]
H=F(1,2);tab=[[0,0,1,0,0],[1,0,2,0,0],[0,0,0,1,2],[0,1,2,2,0],[0,0,0,0,1],[0]*5,[0,0,1,0,0],[0,0,0,0,H],[0]*5,[0]*5,[0,0,0,1,0],[0]*5,[0,1,2,2,0],[0,0,0,H,0],[0]*5,[0]*5]
def rhs(c,a,k):                                                          # as (rational, coefficient of log T)
    t=[F(x) for x in tab[c]];return {(-1,0):(T*t[0],T*t[1]),(-1,1):(-T*t[1],F(0)),(0,0):(t[2],t[3]),(0,1):(-t[3],F(0)),(1,0):(t[4]/T,F(0))}.get((a,k),(F(0),F(0)))
top=[1,0,1,0]+[1]*6+[0]*6;al=[(c,a,k) for a in (-1,0,1,-2,-3,-4,-5) for k in range(m) for c in range(n) if a<=top[c]];ro=lambda rows:fmpq_mat(len(rows),n,[fq(z) for r in rows for z in r]).rank() if rows else 0
eqs={x:equation(*x) for x in al};nzq=[x for x in al if any(eqs[x])];print('equations',len(al),'not identically zero',len(nzq),'RANK',ro([eqs[x] for x in nzq]),'| identically zero with right side not zero:',[x for x in al if not any(eqs[x]) and any(rhs(*x))])
ch=[];rows=[];siz=lambda x:(sum(z!=0 for z in eqs[x]),max(max(abs(z.numerator),z.denominator) for z in eqs[x]))
for x in sorted(nzq,key=siz):
    if ro(rows+[eqs[x]])>len(rows):ch.append(x);rows.append(eqs[x])
A=fmpq_mat(n,n,[fq(z) for r in rows for z in r]);K=A.inv();Kf=[[fr(K[i,t]) for t in range(n)] for i in range(n)]
assert all(sum(Kf[i][t]*rows[t][j] for t in range(n))==(1 if i==j else 0) for i in range(n) for j in range(n))
ga=[tuple(sum(Kf[i][t]*rhs(*ch[t])[h] for t in range(n)) for h in (0,1)) for i in range(n)]
bad=[x for x in al if any(sum(eqs[x][j]*ga[j][h] for j in range(n))!=rhs(*x)[h] for h in (0,1))]
print('T',T,'chosen (function, exponent, log power):',ch);print('all',len(al),'equations hold for gamma = K rhs, in both parts (1 and log T):',not bad,bad[:8]);print('gamma (rational part, coefficient of log T):',[(str(a),str(b)) for a,b in ga])
print('size of K: entries',sum(z!=0 for r in Kf for z in r),'largest numerator or denominator',max(max(abs(z.numerator),z.denominator) for r in Kf for z in r))
from math import lcm
KD=1
for r in Kf:
    for z in r:KD=lcm(KD,z.denominator)
lg={16:4,32:5,64:6}.get(T)
json.dump(dict(K_den=KD,K_int=[[int(z*KD) for z in r] for r in Kf],gamma_log2=[[str(a),str(b*lg)] for a,b in ga] if lg else None,T=T,e=e,m=m,p=p,g1=5,rows='natural; with S -> diag(sig) S use K -> diag(sig) K, L -> sig L sig^-1, q i t j -> q i t j / sig_j',row=[x[0] for x in ch],ex=[[x[1],x[2]] for x in ch],K=[[str(z) for z in r] for r in Kf],q=[[[str(z) for z in r] for r in x] for x in q],L=[[str(z) for z in r] for r in Ly],gamma=[[str(a),str(b)] for a,b in ga]),open(C_+'far_eq_%d.json'%T,'w'))
