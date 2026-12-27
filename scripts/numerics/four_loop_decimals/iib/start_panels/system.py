"""The 56-component system in t, read from the Lean files TwinSpaceTeleSystem, TeleRows and TeleBase."""
import re, math, pickle
from flint import fmpq,fmpz,fmpq_poly
import os
D_=os.environ['QED_DIR']+'/FourLoop/SetTwoB/'
t1=open(D_+'TwinSpaceTeleSystem.lean').read()
FAC=[[[],[1]],[[1],[-1]],[[1],[1]],[[1],[],[1]],[[1],[-1],[1]],[[1],[14],[1]],[[0,1]],[[4,1]],[[-1],[2,1],[-1]],[[1],[2,1],[1]],[[1],[4,-2],[6,12,1],[4,-2],[1]]]
base=open(D_+'TwinSpaceTeleBase.lean').read(); m=re.search(r'def factors[^=]*:=(.*?)(?=\n\n)',base,re.S); assert eval(' '.join(m[1].split()))==FAC
X=fmpq(1,3)
def at(p):   # Poly2 (powers of x, coefficients polynomials in y) at x=1/3 -> polynomial in t
    r=fmpq_poly([])
    for i,c in enumerate(p): r+=fmpq_poly(c)*X**i if c else 0
    return r
F=[at(f) for f in FAC]
def frac(top,den,pows):
    n=fmpq_poly([1])
    for p in top: n*=at(p)
    d=fmpq_poly([den])
    for f,e in zip(F,pows): d*=f**e
    return n,d
def red(n,d):
    if n==0: return n,fmpq_poly([1])
    g=n.gcd(d); n//=g; d//=g; l=d.coeffs()[-1]; return n/l,d/l
E={}
for k in range(16):
    b=re.search(r'def second%d : Comb :=(.*?)(?=\n\n)'%k,t1,re.S)[1]; b=' '.join(b.split())
    for c,top,den,p in re.findall(r'\((\d+), ⟨(\[\[\[.*?\]\]\]|\[\[\[?.*?\]\]\]?), (\d+), \[([^\]]*)\]⟩\)',b):
        n,d=frac(eval(top),int(den),[int(v) for v in p.split(',')] if p.strip() else []); a,e=E.get((k,int(c)),(fmpq_poly([]),fmpq_poly([1]))); E[k,int(c)]=red(a*d+n*e,d*e)
    assert b.count('⟨')==len(re.findall(r'\((\d+), ⟨',b))
rows=open(D_+'TwinSpaceTeleRows.lean').read(); q=re.search(r'def shape.*?:= !\[(.*?)\]\n',rows,re.S)[1]; shape=[tuple(map(int,p)) for p in re.findall(r'\((\d+),\s+(\d+)\)',q)]; assert len(shape)==40
one=fmpq_poly([1]); t=fmpq_poly([0,1]); s=fmpq(4,3)
PW=[(one,one),(t,one),(t**2,one),(t**3,one),(one,t),(one,t**2),(one,t**3),(one,t+4),(one,(t+4)**2),(one,t+4+s),(one,t-s),(one,(t-s)**2)]
for k,(c,m) in enumerate(shape): E[16+k,c]=red(*PW[m])
E={k:v for k,v in E.items() if v[0]!=0}
Dq=one
for n,d in E.values(): Dq=Dq*(d//Dq.gcd(d))
Nq={k:n*(Dq//d) for k,(n,d) in E.items()}
den=1
for f in [Dq]+list(Nq.values()):
    for c in f.coeffs(): den=math.lcm(den,int(c.q))
g=0
for f in [Dq]+list(Nq.values()):
    for c in f.coeffs(): g=math.gcd(g,int((c*den).p))
Z=lambda f:[int((c*den).p)//g for c in f.coeffs()]
DD=Z(Dq); NN={k:Z(v) for k,v in Nq.items()}
if __name__=='__main__':
    print('D',DD,Dq.factor()); print('entries',len(NN),'state rows',sum(k[0]<16 for k in NN),'degree',max(len(c)-1 for c in NN.values()),'bits',max(abs(c) for v in NN.values() for c in v).bit_length())
    print(shape)
    for k,c in sorted(NN.items()):
        if k[0]<16: print(k,c)
