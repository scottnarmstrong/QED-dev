"""Integrated C faces of the BARE densities (no K subtraction), weights up to log order, in the model."""
from hC2 import *
import pickle
c1=pickle.load(open('rb_f2b_t.pkl','rb')); cp=pickle.load(open('rb_f2b_p.pkl','rb'))
def I_(l,L):
    memo={}
    def f(n,m,q):
        if (n,m,q) not in memo:
            def g(x):
                D=x*x+(1-x)*l*l; E=x*x+(1-x)*L*L; pre=x**(1+m)*(x*(1-x))**q; s=q-n
                return pre*(mp.log(E/D) if s==-1 else mp.gamma(s+1)*(D**(-s-1)-E**(-s-1)))
            memo[n,m,q]=mp.quad(g,sorted({mp.mpf(0),mp.mpf(1)}|{z for z in (l*l,l,3*l,mp.mpf('.2'),mp.mpf('.6'),mp.mpf('.95')) if z<1}))
        return memo[n,m,q]
    return f
FL=lambda v:mp.mpf(v.numerator)/v.denominator
def integ(p,I):
    r={}
    for k,v in red(p).items(): r[k[4:6]]=r.get(k[4:6],0)+FL(v)*I(k[0],k[1],k[6])*(I(k[2],k[3],k[7]) if TWO else 1)
    return r
regs=[(mp.mpf('.3'),mp.mpf(7)),(mp.mpf('.05'),mp.mpf(1000)),(mp.mpf('.1'),mp.mpf(30)),(mp.mpf('.7'),mp.mpf(3)),(mp.mpf('.2'),mp.mpf(5)),(mp.mpf('.4'),mp.mpf(50)),(mp.mpf('.15'),mp.mpf(11))]
osA=pa(pa(W1,mono(3,w1=1,x1=1)),rho)
rows=[]
b1=lin((Cface(c1,(0,),1),1)); h2=Cface(c,(0,1),2)
from softIn import onel,P1,EV_md
from res2 import Tt,S1
for g in regs:
    I=I_(*g); TWO=False; y=integ(b1,I); m=integ(e8(osA),I)[(0,0)]; TWO=True; x=integ(h2,I)
    ev=EV_md((g[0]**2,g[1]**2)); F2=onel('',P1,ev,4); F1=onel('',Tt,ev,4)/8; ms=onel('',S1,ev,4)/2
    print(g,'m from os',mp.nstr(m,12),'m1',mp.nstr(ms,12),'\n f2b C:',{k:mp.nstr(v,14) for k,v in y.items()},' h C:',{k:mp.nstr(v,14) for k,v in x.items()})
    rows.append((y[(0,1)],F1,ms,x.get((0,1),0),x.get((0,2),0),x.get((1,0),0),F2))
def fitl(target,cols):
    n=len(cols[0]); A=mp.matrix(n,n); b=mp.matrix(n,1)
    for i in range(n): b[i]=target[i]; 
    for i in range(n):
        for j in range(n): A[i,j]=cols[i][j]
    s=mp.lu_solve(A,b); return [mp.nstr(z,12) for z in s],[mp.nstr(target[i]-sum(s[j]*cols[i][j] for j in range(n)),5) for i in range(n,len(cols))]
print('f2b (0,1) = a F1_1 + b m1:',fitl([r[0] for r in rows],[(r[1],r[2]) for r in rows]))

for nm,i in (('(0,1)',3),('(0,2)',4),('(1,0)',5)): print('h',nm,'= [F2F1, F2m, m^2, mF1]',fitl([r[i] for r in rows],[(r[6]*r[1],r[6]*r[2],r[2]**2,r[2]*r[1]) for r in rows]))
# mass counterterm: A -> m, lower block = f2b(p) with the cofactor Mof (block 2 remains)
Mi=swp(Mof(c)); ins=Cface(Mi,(0,),2)
TWO=False; MM_=Mof(swp(Mof(c))); mm_=Cface(MM_,(),2); print('double cofactor weights',{k[4:6]:str(v) for k,v in mm_.items()})
R2=[]
for g,r in zip(regs,rows):
    I=I_(*g); TWO=False; u=integ(ins,I); R2.append(u); m=r[2]/2
    full={k:v for k,v in (((0,1),r[3]),((0,2),r[4]),((1,0),r[5]))}
    ct={k:full[k]-2*m*u.get(k,0)+m*m*FL(mm_.get(k+(0,0),Q(0))if False else sum((v for q,v in mm_.items() if q[4:6]==k),Q(0))) for k in full}
    rows[rows.index(r)]=r+(ct[(0,1)],ct[(0,2)],ct[(1,0)])
for nm,i in (('(0,1)',7),('(1,0)',9)): print('after OS mass cofactor subtraction',nm,[mp.nstr(r[i],5) for r in rows])
print('(0,2) after = [F2F1, F2m, m]',fitl([r[8] for r in rows],[(r[6]*r[1],r[6]*r[2],r[2]) for r in rows]))
print('(0,2) before = [F2F1, F2m, m^2, m*ins02]',fitl([r[4] for r in rows],[(r[6]*r[1],r[6]*r[2],r[2]**2,r[2]*u[(0,2)]) for r,u in zip(rows,R2)]))
