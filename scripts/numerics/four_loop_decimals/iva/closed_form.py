"""The closed form of the weighted integrand in Arb, with the coefficients read from the Lean file
SetFourA/Num/TableData.lean. A transcription of the definitions in SetFourA/Num/Statement.lean.
Writes no Lean file."""
import re
from flint import arb,acb,ctx
from repository import NUM
ctx.prec=300
src=(NUM/'TableData.lean').read_text()
ent={(int(a),int(b)):eval(t) for a,b,t in re.findall(r'def entry(\d)(\d) : List Terms := (\[.*?\]\])',src,re.S)}
assert re.search(r'!\[!\[entry00, entry01',src) and len(ent)==30
PI=arb.pi()
def ratioLen(r,w):return [r,arb(1),1+r*w]
def area(r,w):return (1-w**2)*((2+r*w)**2-r**2)
def jac(M,r,w):return r**3*M**8*(1+r*w)*area(r,w).sqrt()/(48*PI)
def D(v,t):   # dilogAngle in the form Im Li2(z) + log v * arg(1-z), z=v e^{it}
    z=acb((v*t.cos()),(v*t.sin()))
    return z.polylog(2).imag+(v.log()*(1-z).arg() if v<1 else 0)
def dec(Q):return 2/(Q+(Q*Q+4).sqrt())
def bub(Q):return -4*dec(Q).log()/(Q*(Q*Q+4).sqrt())
def pho(Q):return -arb(5)/9+4/(3*Q**2)+(Q**2+4)*(Q**2-2)*bub(Q)/(6*Q**2)
def closed(M,r,w):
    rl=ratioLen(r,w);s=[M*q for q in rl];A=area(r,w)
    co=[(rl[(i+1)%3]**2+rl[(i+2)%3]**2-rl[i]**2)/(2*rl[(i+1)%3]*rl[(i+2)%3]) for i in range(3)]
    al=[c.acos() for c in co];dA=M**2*r*A.sqrt()/2
    tri=sum(D(arb(1),2*al[i])-D(dec(s[i])**2,2*al[i]) for i in range(3))/dA
    def ang(i):
        z=dec(s[(i+1)%3])*dec(s[(i+2)%3]);return (z*(1-co[i]**2).sqrt()/(1+z*co[i])).atan()/dA
    E=[2*dec(q)/q for q in s]+[ang(i) for i in range(3)]
    def V(i):return [tri,bub(s[0])/r**2,bub(s[1]),bub(s[2])/(1+r*w)**2,(1 if i<3 else M**2)/(r*(1+r*w))**2]
    h=w*(2+r*w);S=M**2
    def ev(e):
        v=arb(0)
        for p in reversed(e):v=sum((c*r**a*h**b for a,b,c in p),arb(0))+S*v
        return v
    tot=sum(E[i]*ev(ent[i,j])*V(i)[j] for i in range(6) for j in range(5))
    fac=M**2/(48*PI*r*(1+r*w)*A*A.sqrt()*(A+(M*(1+r*w))**2)**2)
    return fac*tot,sum(pho(q) for q in s)
