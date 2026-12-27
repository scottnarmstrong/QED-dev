"""Multiplies numerator and denominator of the system by a quadratic polynomial: end_1.pkl -> end_1w.pkl."""
import pickle,time
from flint import fmpz_poly
t0=time.time();z=pickle.load(open('end_1.pkl','rb'));lb=z['lb'];n=54;P=[2,25,150];Q=[2,23,138]
m=lambda a,b:[int(x) for x in (fmpz_poly(a)*fmpz_poly(b)).coeffs()]
z['Dx']=m(z['Dx'],P);z['NX']={k:m(c,P) for k,c in z['NX'].items()};z['KK']+=2;z['DRX']=m(z['DRX'],Q);z['RX']=[{j:m(c,Q) for j,c in r.items()} for r in z['RX']];z['dmax']+=2
r=z['r'];p=z['p'];KK=z['KK'];from fractions import Fraction as Fr
ev=[Fr(x) for x in z['ev']];dl=z['dl'];SI=[[fmpz_poly(c) for c in q] for q in z['SI']];LI=z['LI']
DI=fmpz_poly([c<<(lb*(KK-k)) for k,c in enumerate(z['Dx'])]);NI={q:fmpz_poly([c<<(lb*(KK+r-k)) for k,c in enumerate(f)]) for q,f in z['NX'].items()}
yp=lambda k:fmpz_poly([0]*k+[1]);z0=fmpz_poly([]);col=[[] for _ in range(n)];rl=[[] for _ in range(n)]
for (k,j),f in NI.items():col[j].append((k,f))
for (i,l),c in LI.items():rl[i].append((l,c))
def I1(i,j):
    s=SI[i][j];e=int((p+ev[i])*dl[i]);a=fmpz_poly([(k*dl[i]-e)*int(x) for k,x in enumerate(s.coeffs())])
    for l,c in rl[i]:
        if SI[l][j]!=0:a-=yp(int(ev[i]-ev[l]))*c*SI[l][j]
    return yp(r)*DI*a+dl[i]*sum((SI[i][k]*f for k,f in col[j] if SI[i][k]!=0),z0)
e1=[];l1=0;lo=999
for i in range(n):
    q=[]
    for j in range(n):
        c=I1(i,j).coeffs();q.append(max((abs(int(x)).bit_length() for x in c),default=0));l1=max(l1,len(c))
        if c:lo=min(lo,next(t for t,x in enumerate(c) if x!=0))
    e1.append(q)
print('order of the remainder',lo,z['k1'],'length',l1,z['l1'],'bits',max(map(max,e1)),max(map(max,z['e1'])),'time',round(time.time()-t0));assert lo==z['k1'];z['e1']=e1;z['l1']=l1
pickle.dump(z,open('end_1w.pkl','wb'))
