import pickle,sys
from mpmath import *
mp.dps=34
es,W=pickle.load(open('QED-he6/plans/scheme/work/asm/dr_vals.pkl','rb')); es=[mpf(e.numerator)/e.denominator for e in es]; W=[[mpf(x) for x in w] for w in W]
def J1(a,b,d): return gamma(a+b-d/2)*gamma(d-2*a-b)/(gamma(b)*gamma(d-a-b))
def lau(f,p=4):  # Laurent coefficients e^-p.. from values
    v=[y*e**p for e,y in zip(es,f)]; n=len(es); A=matrix(n,n)
    for i,e in enumerate(es):
        for j in range(n): A[i,j]=e**j
    c=lu_solve(A,matrix(v)); return [nstr(c[i],9) for i in range(p+1)]
rows={k:[] for k in 'J22 J31 J121 J112 J211 J13B K12-S1j1 K12'.split()}
for e,w in zip(es,W):
    d=4-2*e; g=gamma(1+e)
    for k,v in zip('J22 J31 J121 J112 J211'.split(),w[6:]): rows[k].append(v)
    rows['J13B'].append(J1(1,3,d)*J1(1,1,d)/g**2)
    m1=(3-2*e)/(e*(1-2*e)); F12=(w[0]+w[1])/8
    gA=gamma(d/2)*gamma(2-d/2)*gamma(4-d)/g**2; gB=gamma(2-d/2)**2/g**2; V1=2*(d-2)/d/e; V2=(4*(d**2-5*d+10)*gA+2*(d**3-11*d**2+40*d-52)*gB)/(d*(d-2)*(d-3))
    from_ = None
    z2=mpf(9)/2/e**2+mpf(51)/4/e+mpf(433)/8-24*zeta(3)+16*pi**2*log(2)-13*pi**2
    phi2=m1**2-z2; K12=phi2-V2-V1*m1+V1**2; rows['K12'].append(K12); rows['K12-S1j1'].append(K12-2/e*(m1-V1-2/e))
for k,v in rows.items(): print(k,'eps^-4..0',lau(v))
