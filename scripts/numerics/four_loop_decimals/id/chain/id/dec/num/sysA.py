"""The system of closed29.json."""
import json,flint as fl
B='@W@/id/dec/'; J=json.load(open(B+'closed29.json')); n=len(J['f']); f=J['f']
def P(q):
    o=[0]*(max([b for _,b,_ in q],default=0)+1)
    for a,b,c in q: assert a==0; o[b]+=c
    return fl.fmpz_poly(o)
A={}
for i,r in enumerate(J['A']):
    for j,a,b in r:
        x,y=P(a),P(b); g=x.gcd(y); x,y=x//g,y//g
        if y.coeffs()[-1]<0: x,y=-x,-y
        assert (i,j) not in A; A[i,j]=(x,y)
S=fl.fmpz_poly([0,1])
def ordp(y,p):
    k=0
    while True:
        q,r=divmod(y,p)
        if r: return k
        y=q;k+=1
if __name__=='__main__':
    print('n',n,'entries',len(A),f)
    for a in (0,1,2,4,16):
        m={k:ordp(y,S+a) for k,(x,y) in A.items()}; print('s = -%d'%a,'max pole',max(m.values()),{(f[i],f[j]):v for (i,j),v in m.items() if v>1})
    print('degree at infinity: max deg num - deg den',max(x.degree()-y.degree() for x,y in A.values()),{(f[i],f[j]):x.degree()-y.degree() for (i,j),(x,y) in A.items() if x.degree()-y.degree()>-1})
    c=1
    for x,y in A.values():
        for q,_ in y.factor()[1]: c=c
        k=int(y.factor()[0]); import math; c=c*k//math.gcd(c,k)
    print('integer content of denominators',c)
