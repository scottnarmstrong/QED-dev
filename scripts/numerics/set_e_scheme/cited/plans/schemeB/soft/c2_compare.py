"""Laptop C2 of f3h (sharp damping) against the hand formula -4 [ kappa(a1) V(a2) + (1<->2) ] at fixed photon parameters a1, a2, electron-integrated.
kappa = Sigma'_os - W# (density at fixed a), V = raw one-loop F2 density from trace2b. Every one-variable integral is reduced exactly to the
basis J_h, J_{h+1} (h=d/2; J_q = int_a^inf s^-q exp(-(s-2a+a^2/s)) ds), boundary a^-h, sharp exp(-a) a^-h; coefficients mod p at random a1,a2."""
import sys,json,random
sys.path.insert(0,'QED-he6/plans/f3jcoef'); import trace2b as T
from math import comb,factorial
P=2**61-1; iv=lambda x:pow(x%P,P-2,P)
K=json.load(open(sys.argv[1])); d=K['d']%P; h=d*iv(2)%P; random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
NEG=sys.argv[3] if len(sys.argv)>3 else ''
add=lambda u,v,c=1:[(x+c*y)%P for x,y in zip(u,v)]
class One:
    def __init__(s,a): s.a=a; s.ia=iv(a); s.J={0:[1,0,0,0],1:[0,1,0,0]}
    def j(s,m):
        if m in s.J: return s.J[m]
        if m>1:   # a^2 J_{m} = (h+m-2) J_{m-1} + J_{m-2} - a^{-(m-2)} bdry
            r=add([x*(h+m-2)%P for x in s.j(m-1)],s.j(m-2)); r[2]=(r[2]-pow(s.ia,m-2,P))%P; r=[x*s.ia%P*s.ia%P for x in r]
        else:     # J_m = a^2 J_{m+2} - (h+m) J_{m+1} + a^{-m} bdry
            r=add([x*s.a%P*s.a%P for x in s.j(m+2)],s.j(m+1),-(h+m)); r[2]=(r[2]+pow(s.a,-m,P))%P
        s.J[m]=r; return r
    def E(s,p,m):   # int de e^p s^-(h+m) E
        r=[0]*4
        for i in range(p+1): r=add(r,s.j(m-i),comb(p,i)*pow(-s.a,p-i,P))
        return r
    def S(s,p,m):   # int de e^p s^-(h+m) exp(-a)
        den=1
        for i in range(1,p+2): den=den*(h+m-i)%P
        return [0,0,0,factorial(p)*iv(den)%P*(pow(s.a,p+1-m,P) if p+1>=m else pow(s.ia,m-p-1,P))%P]
    def mon(s,i,j,k,w):   # laptop monomial w^i x^j delta^k with measure e de w^h; rule: E - S if i>0, else E
        c=pow(s.a,k,P); r=[c*x%P for x in s.E(1+j+k,i+j+k)]
        return add(r,[c*x%P for x in s.S(1+j+k,i+j+k)],-1) if i else r
    def kappa(s):   # w^h{E[(2-d)(1-x)+2 delta((2-d)(1-x)+d)] - S (2-d)(1-x)}, measure de; 1-x=a/s, delta=a e/s
        a=s.a; r=[(2-d)*a%P*x%P for x in s.E(0,1)]
        r=add(r,s.E(1,2),2*a*a*(2-d)); r=add(r,s.E(1,1),2*a*d)
        return r if NEG=='noW' else add(r,s.S(0,1),-(2-d)*a)
    def V(s):
        r=[0]*4
        for k,c in T.oneloop().items():
            l1,l2=k[0],k[2]; n=1-l1; assert l1<=1 and n<=2,k
            cc=sum(int(q.p)*iv(int(q.q))*pow(d,int(e[0]),P) for e,q in c.to_dict().items())%P*(-1)**(l1+l2)
            # <(k^2)^n>, centre^2=-x^2, <z z>=w/2: 1; d w/2 - x^2; (dw/2-x^2)^2+d w^2/2-2 w x^2   -> list (coef, pow of w, pow of x)
            M={0:[(1,0,0)],1:[(h,1,0),(-1,0,2)],2:[(h*h+h,2,0),(-2*h-2,1,2),(1,0,4)]}[n]
            for q,wp,xp in M:
                if l2>=1: r=add(r,s.E(l2-1+xp,wp+xp),cc*q*iv(factorial(l2-1)))
                else:
                    assert l2==0,k      # electron power 0: boundary value e=0
                    if xp==0: r[2]=(r[2]+cc*q*pow(s.ia,wp,P))%P
        return r
print('d',d,'one-loop labels',sorted((k[0],k[2]) for k in T.oneloop()))
for t in range(3):
    A,B=One(random.randrange(1,P)),One(random.randrange(1,P)); L=[[0]*4 for _ in range(4)]
    for (w1,x1,w2,x2,z0,z3,d1,d2),v in K['K']:
        assert (z0,z3)==(0,2); u,q=A.mon(w1,x1,d1,0),B.mon(w2,x2,d2,0)
        for i in range(4):
            for j in range(4): L[i][j]=(L[i][j]+v*u[i]%P*q[j])%P
    ka,kb,va,vb=A.kappa(),B.kappa(),A.V(),B.V(); R=[[(ka[i]*vb[j]+va[i]*kb[j])%P for j in range(4)] for i in range(4)]
    piv=next((i,j) for i in range(4) for j in range(4) if R[i][j]); c=L[piv[0]][piv[1]]*iv(R[piv[0]][piv[1]])%P
    bad=sum((L[i][j]-c*R[i][j])%P!=0 for i in range(4) for j in range(4)); c=c if c<P//2 else c-P
    print('point',t,'nonzero entries L/R',sum(x!=0 for r in L for x in r),sum(x!=0 for r in R for x in r),'ratio laptop/hand =',c,' mismatches',bad)
