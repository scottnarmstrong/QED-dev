"""Coefficients of the limit at s = 0 from rest/taylor.json."""
import json,store
from flint import fmpq_poly as Q, fmpq, fmpz_poly
from math import factorial
t=json.load(open('@W@/id/dec/rest/taylor.json'))['loops']
e=Q([0,1]); 
def fr(c): return Q([int(x) for x in c[0]] or [0]),Q([int(x) for x in c[1]])
def red(n,d):
    if n==0: return Q([0]),Q([1])
    g=n.gcd(d); n,d=n/g,d/g
    n=Q(n) if not isinstance(n,Q) else n; 
    return n,d
def div(a,b):
    q,r=divmod(a,b); assert r==0; return q
def rf(n,d):
    if n==0: return Q([0]),Q([1])
    g=n.gcd(d); n,d=div(n,g),div(d,g)
    m=fmpq(1)
    den=n.denom()*1; n2=n*n.denom(); d2=d*n.denom()
    k=d2.denom(); n2,d2=n2*k,d2*k
    from math import gcd
    g=0
    for x in list(n2.coeffs())+list(d2.coeffs()): g=gcd(g,int(x.p))
    n2,d2=n2/g,d2/g
    if d2[0]<0 or (d2[0]==0 and d2.coeffs()[-1]<0): n2,d2=-n2,-d2
    return n2,d2
val=lambda p:next(i for i,x in enumerate(p.coeffs()) if x!=0)
W=Q([3]);U=3-2*e
two={};one={}
for k in range(1,9):
    n=k+1
    for V,v in (('V0',0),('V2',1),('V7',2)):
        a,b=fr(t['3']['coeff'][V][n]); two[k,v]=rf(a,b*e**3*W*16)
    a,b=fr(t['2']['coeff']['V0'][n]); y=-2*(k+2*e)
    one[k]=rf(-a*y,b*e*e**2*(e-1)**2*W*4)
for k in range(1,9): print(k,[(n.degree(),d.degree(),(val(n) if n!=0 else None)-val(d)) for n,d in (two[k,0],two[k,1],two[k,2],one[k])])
store.dump({'two':{a:([str(x) for x in n.coeffs()],[str(x) for x in d.coeffs()]) for a,(n,d) in two.items()},'one':{a:([str(x) for x in n.coeffs()],[str(x) for x in d.coeffs()]) for a,(n,d) in one.items()}},open('lim.json','w'))
tot=sum(len(str(x))+2 for n,d in list(two.values())+list(one.values()) for x in n.coeffs()+d.coeffs()); print('chars',tot)
print(two[1,2]); print(one[1]); print(one[2])
for k in range(1,9):
    a,b=fr(t['1']['coeff']['V0'][k+1]); x=-2*(k+e)
    A=(a*x, b*e*(e-1)*W)
    c=Q([1])
    for j in range(k): c=c*(-1-e-j)
    f=fmpq(4*factorial(k+1)**2,3*factorial(2*k+3)*factorial(k)); B=U*c*f
    A2=(a*x*(x-1)/2,b*e*(e-1)*W)
    r=A[0]-B*A[1]
    c2=Q([1])
    for j in range(k): c2=c2*(-2-e-j)
    B2=-U*((1+e)*c2-c/2)*f
    print(k,r==0,A2[0]-B2*A2[1]==0)
