"""Rows at the inner singular points for the functions 1..49:  x U' = A(x) U,  A_il = N_il/D_i integer polynomials.
one: T = 1 + 5x/8 (x = 1 is T = 13/8), rows q with q(0) in the row space of the residue matrix, exponent 0.
sixteen: T = 16 - 7x (x = 1 is T = 9), row x^(-3/2) q with q(0) A(0) = 3/2 q(0).
Residual: 2 x q' - h q + 2 q A = O(x^mu)."""
import sys; 
from end_cert import *
SUB={'one':([8,5],[8],0),'sixteen':([16,-7],[1],3)}
def system1(end):
    P,Rr,h=SUB[end]; P=fmpq_poly(P); Rr=fmpq_poly(Rr); W=P.derivative()*Rr; z=fmpq_poly([0,1]); rows=[]
    def hom(l,d):
        s=fmpq_poly([0])
        for k,c in enumerate(l):
            if c: s+=c*P**k*Rr**(d-k)
        return s
    for i in range(1,50):
        den=[[-q,1] for q,e in zip(pol,AE[i]) for _ in range(e)]; ent={j:x for j,x in enumerate(D['am'][i]) if x and any(x)}; assert 0 not in ent
        d=max([len(den)]+[len(x)-1 for x in ent.values()]); dh=fmpq_poly([D['ak'][i]])*Rr**(d-len(den))
        for f in den: dh*=hom(f,1)
        dh*=Rr*Rr; L=fmpq_poly([1]); red={}
        for l,x in ent.items():
            a=z*W*hom(x,d); b=dh; g=a.gcd(b); a//=g; b//=g; c=b(0); assert c!=0,(i,l); a*=1/c; b*=1/c; red[l-1]=(a,b); L=L*b//L.gcd(b); L*=1/L(0)
        out={l:a*(L//b) for l,(a,b) in red.items()}; den=fmpz(1)
        for x in [L]+list(out.values()):
            q=x.denom(); den=den*q//den.gcd(q)
        cv=lambda x: [int((c*den).p) for c in x.coeffs()]
        dn=cv(L); en={l:cv(a) for l,a in out.items()}; dn+=[0]*(max(map(len,en.values()),default=0)-len(dn)); rows.append((dn,en))
    return rows,h
def residue(rows): 
    n=len(rows); return fmpq_mat(n,n,[fmpq(e[l][0],d[0]) if l in e else fmpq(0) for d,e in rows for l in range(n)])
