"""Own check, momentum space, symbolic d: T_{C1} and T_{C2} of the marked-word labels [i,j,k] = D1^-i D2^-j D12^-k (photons 1/k1^2 1/k2^2 implicit).
D12 = D1 + D2 + 2 k1.k2 exactly; k1.k2 = P1 P2 + T (P = p.k, p^2 = 1, T = transverse product); average over the transverse directions of the soft
momentum: <T^2m> = (2m-1)!! (k1perp^2 k2perp^2)^m / ((d-1)(d+1)...(d+2m-3)); kperp^2 = K - P^2; P1 = (K1 - D1)/2 for the soft photon.
omega of the soft photon alone: 2 + 2(K1 power) + (D1 power); terms with omega <= 0 are kept (D1, K1 exact).
T_C2 is computed as T_C1 of the label with the names exchanged, so in its output D1, K1 belong to the soft photon 2 and P2 means p.k1."""
import sympy as sp
d,K1,D1,Y1,K2,D2,Y2,P2,P1,T=sp.symbols('d K1 D1 Y1 K2 D2 Y2 P2 P1 T')
FD=sp.QQ.frac_field(d)
def TC(i,j,k,order=8):
    X=D1+2*(P1*P2+T); f=0
    for n in range(order+1): f+=sp.binomial(-k,n)*X**n*Y2**(k+n)
    f=sp.expand(f*Y1**i*Y2**j); out=0
    for (m,cp),c in sp.Poly(f,T,P1).terms():
        if m%2: continue
        av=sp.Integer(sp.factorial2(m-1)) if m else sp.Integer(1)
        for q in range(m//2): av=av/(d-1+2*q)
        term=sp.expand(c*P1**cp*((K1-P1**2)*(K2-P2**2))**(m//2)).subs(P1,(K1-D1)/2)
        pl=sp.Poly(sp.expand(term),K1,D1,Y1,K2,D2,Y2,P2,domain=FD)
        for (a,b,y1,e3,e4,y2,e5),cc in pl.terms():
            if 2+2*a+b-y1<=0: out+=av*cc.as_expr()*K1**a*D1**(b-y1)*K2**e3*D2**(e4-y2)*P2**e5
    return sp.simplify(out)
L={'e [2,1,1]':(2,1,1),'b [1,2,1]':(1,2,1),'g [1,1,2]':(1,1,2),'j [2,0,2]':(2,0,2),'h [3,0,1]':(3,0,1),'h row [3,1,0]':(3,1,0)}
for n,(i,j,k) in L.items(): print('%-14s T_C1 = %-40s  T_C2 = %s'%(n,TC(i,j,k),TC(j,i,k)))
h=sp.simplify(TC(3,0,1)-TC(3,1,0)); print('h pair: T_C1([3,0,1]-[3,1,0]) =',sp.factor(h),' = -(1-P2)[2,2,0]:',sp.simplify(h+(1-P2)/(D1**2*D2**2))==0)
print('control: the product coefficient alone (-[2,2,0]) is different:',sp.simplify(h+1/(D1**2*D2**2))!=0)
tot=sp.simplify(TC(2,1,1)+TC(2,1,1)+TC(2,0,2)+2*h)   # e, b (T_C2 of [1,2,1] = T_C1 of [2,1,1] after renaming), j, h twice (gaps 1 and 3)
print('nested sum per orientation, e + b + j + 2 x h pair =',sp.factor(tot),' = (1+2P2)[2,2,0]:',sp.simplify(tot-(1+2*P2)/(D1**2*D2**2))==0)
