"""The whole chain in balls (python-flint), no proof: the solution fixed by K1, K3, K6, K7 = 48 K5 - 54 K4, G(0) and the behaviour at
0, 1, 16, infinity; the integral; the errors at the end for given numbers of bits. Inputs: A, and the closed forms below."""
import sys,pickle; sys.argv=['x','600','900']
from count import *
import time; T_=time.time(); K=600; NK=n+1
def say(*a): print('%4.0fs'%(time.time()-T_),*a,flush=True)
mid=lambda M: arb_mat([[x.mid() for x in r] for r in M.tolist()])
pi=arb.pi(); z3=arb(3).zeta(); z5=arb(5).zeta(); l2=arb(2).log(); a4=arb(1)/2; a4=arb(1).__truediv__(2).polylog(4)
a1E=arb(20)/3*a4+arb(5)/18*l2**4-arb(5)/18*pi**2*l2**2-arb(22)/3*pi**2*l2-arb(139)/2160*pi**4+arb(103)/72*pi**2*z3+arb(23)/6*pi**2+arb(241)/24*z3-arb(235)/24*z5-arb(101)/64
KV={1:arb(1)/616,3:(3*z3-2*pi**2*l2)/4928,6:(z3+2*pi**2*l2)/39424}
E4=toarb(ext(an(4)[0])); nc=E4.ncols()
V575=frame(4,fmpq(7,4),0,K,0,True)*E4; V225=frame(4,fmpq(-7,4),0,K,0,True)*E4
V9=reg(fmpq(59,8),fmpq(23,4),9,K)*V575; say('at 9')
H16=hstack(frame(16,-7,0,K,0,True),frame(16,-7,fmpq(1,2),K,0,True,False)).inv(); C16=H16*V9
m16=arb_mat([[C16[n-1,j] for j in range(nc)]]); X16=arb_mat([[C16[i,j] for j in range(nc)] for i in range(n-1)]+[]) 
V23=frame(16,7,0,K,0,True)*X16   # the analytic part; the relation m16 removes the rest
V40=reg(fmpq(63,2),23,40,K)*V23; say('at 40')
Fi=frame(None,fmpq(1,40),0,K,-2); Li=Fi.inv(); Ci=Li*V40
Ye,Ge,Pe,_=local(None,5,kmin=-2,Kex=5); rows=[]
for k,y in Ge.items():
    for a,m in y.items():
        if k<0 or (k==0 and a): rows+=[r+[fmpq(0)] for r in rowsof(m)]
rows.append([fmpq(0)]*Pe+[fmpq(1)])
E,rk=fmpq_mat(len(rows),Pe+1,[x for r in rows for x in r]).rref(); Ri=toarb(fmpq_mat(rk,Pe+1,[E[i,j] for i in range(rk) for j in range(Pe+1)]))
mi=Ri*Ci; li=Ri*Li; say('infinity',rk)
V163=reg(fmpq(31,16),fmpq(9,4),fmpq(13,8),K)*V225
C1=frame(1,fmpq(5,8),0,K,0).inv()*V163; rows=[]
Y1,G1,P1,_=local(1,5,Kex=5)
for M in (Y1,G1):
    for k,y in M.items():
        for a,m in y.items():
            if a or k<0: rows+=[r+[fmpq(0)] for r in rowsof(m)]
E,rk=fmpq_mat(len(rows),P1+1,[x for r in rows for x in r]).rref(); m1=toarb(fmpq_mat(rk,P1+1,[E[i,j] for i in range(rk) for j in range(P1+1)]))*C1
V38=frame(1,fmpq(-5,8),0,K,0,True)*C1; say('at 3/8')
L0=hstack(frame(0,fmpq(3,8),0,K,0),frame(0,fmpq(3,8),fmpq(1,2),K,0)).inv(); C0=L0*V38; r0=[]; rh0=[]
Ya,Ga,Pa,_=local(0,5,Kex=5); Yb,Gb,Pb,_=local(0,5,s=fmpq(1,2),Kex=5)
for k,y in Ga.items():
    for a,m in y.items():
        if k<0 or (k==0 and a): r0+=[r+[fmpq(0)]*(1+Pb) for r in rowsof(m)]
for k,y in Gb.items():
    for a,m in y.items():
        if k<0: r0+=[[fmpq(0)]*(Pa+1)+r for r in rowsof(m)]
E,rk=fmpq_mat(len(r0),n,[x for r in r0 for x in r]).rref(); R0=[[E[i,j] for j in range(n)] for i in range(rk)]+[[fmpq(0)]*Pa+[fmpq(1)]+[fmpq(0)]*Pb]
R0=toarb(fmpq_mat(rk+1,n,[x for r in R0 for x in r])); m0=R0*C0; l0=R0*L0
kr=arb_mat([[V575[i,j] for j in range(nc)] for i in (1,3,6)]+[[V575[7,j]+54*V575[4,j]-48*V575[5,j] for j in range(nc)]])
MM=arb_mat(m16.tolist()+mi.tolist()+m1.tolist()+m0.tolist()+kr.tolist()); q=MM.nrows()
rhs=arb_mat([[arb(0)]]*(q-5)+[[3072*3*a1E],[KV[1]],[KV[3]],[KV[6]],[arb(0)]])
say('relations',q,'unknowns',nc)
# choose nc independent rows by pivots, solve, test the others
A=[[x/max((abs(y.mid()) for y in r),key=lambda y: float(y.log().mid()) if y>0 else -1e9) for x in r] for r in MM.tolist()]; left=list(range(q)); pick=[]; W=[r[:] for r in A]; lg=lambda x: float((abs(x.mid())+arb(2)**-2000).log().mid())/0.6931471805599453
for _ in range(nc):
    b=max((lg(x),i,j) for i in left for j,x in enumerate(W[i])); pick.append(b[1]); left.remove(b[1]); p=[x/W[b[1]][b[2]] for x in W[b[1]]]; p=[x.mid() for x in p]
    for i in left: f=W[i][b[2]]; W[i]=[(x-f*y).mid() for x,y in zip(W[i],p)]
    last=b[0]
say('smallest pivot 2^%.0f'%last,'rows left over',left)
Mq=mid(arb_mat([MM.tolist()[i] for i in pick])); a=mid(Mq.solve(arb_mat([rhs.tolist()[i] for i in pick]))); res=mid(MM*a-rhs)
say('largest rest of the other relations 2^%.0f'%max(lg(res[i,0]) for i in left))
F9=V9*a; say('G(9)',F9[0,0].str(30,radius=False))
if __name__=='__main__':
    st=lambda M:[[x.mid().str(200,radius=False) for x in r] for r in M.tolist()]
    pickle.dump(dict(a=st(a),V575=st(V575),V225=st(V225),V9=st(V9),V23=st(V23),V40=st(V40),V163=st(V163),V38=st(V38),MM=st(MM),rhs=st(rhs),m16=st(m16),m1=st(m1),B4=[[str(x) for x in r] for r in ext(an(4)[0]).tolist()]),open(STORE+'chain.pkl','wb'))
