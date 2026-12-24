"""Ring identities behind the residual, checked symbolically to order e^6 (x = e^2)."""
import sympy as sp
x=sp.Symbol('x'); O=4
S=lambda n,k0=1:sp.symbols(' '.join(f'{n}{i}' for i in range(k0,O)))
def ser(f): return sp.expand(sp.series(sp.expand(f),x,0,O).removeO())
# bare form factors with mass insertion variable h (coefficient of h^j): F_n(h)=F_n0+h F_n1+h^2 F_n2
def FF(n): return {(i,j):sp.Symbol(f'{n}_{i}{j}') for i in range(1,O) for j in range(0,O-i)}
f1,f2=FF('F1'),FF('F2')
def ev(f,X,h): return sum(v*X**i*h**j for (i,j),v in f.items())
# 1. frozen model: vertices 1+d1, lines (1+d2)k+(1+dm)m ; quenched, 1PI on-shell
d1=sum(sp.Symbol(f'a{i}')*x**i for i in range(1,O)); d2=sum(sp.Symbol(f'b{i}')*x**i for i in range(1,O)); dm=sum(sp.Symbol(f'c{i}')*x**i for i in range(1,O))
r=lambda a,b:ser((1+a)*ser(sum((-b)**k for k in range(O))))
X=ser(x*r(d1,d2)**2); h=ser(r(dm,d2)-1)
F2r=ser((1+d1)*ev(f2,X,h)); F1r=ser(d1+(1+d1)*ev(f1,X,h))
print('order x^2 of F2 ren:',sp.collect(F2r.coeff(x,2),[f2[1,0],f2[1,1]]))
print('order x^3 of F2 ren:',sp.collect(F2r.coeff(x,3),[f2[2,0],f2[2,1],f2[1,0],f2[1,1],f2[1,2]]))
# on-shell: d1=d2, charge condition F1r=0 , h=h(x) on-shell mass
Z=ser(F2r.subs({sp.Symbol(f'b{i}'):sp.Symbol(f'a{i}') for i in range(1,O)}))
F1z=ser(F1r.subs({sp.Symbol(f'b{i}'):sp.Symbol(f'a{i}') for i in range(1,O)})); sol={}
for i in range(1,O):
    e=F1z.coeff(x,i).subs(sol); a=sp.Symbol(f'a{i}'); sol[a]=sp.expand(sp.solve(e,a)[0])
model=sp.expand(Z.coeff(x,3).subs(sol).subs(sol).subs(sol))
# 2. DR formula  a = F2h/(1+F1h) with mass shift M=sum m_i x^i
m=sum(sp.Symbol(f'm{i}')*x**i for i in range(1,O)); a=ser(ev(f2,x,m)*ser(sum((-ev(f1,x,m))**k for k in range(O))))
hs=ser(h.subs({sp.Symbol(f'b{i}'):sp.Symbol(f'a{i}') for i in range(1,O)}).subs(sol)); sm={}
for i in range(1,O): sm[sp.Symbol(f'm{i}')]=hs.coeff(x,i)
print('frozen counterterm polynomial = F2h/(1+F1h):',sp.expand(sp.expand(a.coeff(x,3).subs(sm))-model.subs(sol))==0)
print('a3 =',sp.collect(sp.expand(a.coeff(x,3)),[f2[2,0],f2[1,0]]))
# 3. K scheme with independent constants: ext vertex u, internal vertex v, wave w, mass mu ; soft atoms
u=sum(sp.Symbol(f'u{i}')*x**i for i in range(1,O)); v=sum(sp.Symbol(f'v{i}')*x**i for i in range(1,O)); w=sum(sp.Symbol(f'w{i}')*x**i for i in range(1,O)); q=sum(sp.Symbol(f'q{i}')*x**i for i in range(1,O))
XK=ser(x*r(v,w)**2)              # K-renormalized functions are bare ones at X=XK(x), h = q + h'
g1={k:sp.Symbol(f'K1_{k[0]}{k[1]}') for k in f1}; g2={k:sp.Symbol(f'K2_{k[0]}{k[1]}') for k in f2}
def Kd(f,add): # K functions of (x,h')
    y=sp.Symbol('y'); e=sp.expand((add+(1+u)*ev(f,XK,q+y))); e=sum(sp.expand(e).coeff(x,i)*x**i for i in range(0,O)); return {(i,j):sp.expand(e.coeff(x,i).coeff(y,j)) for (i,j) in f}
G2=Kd(f2,0); G1=Kd(f1,u)
t=sum(sp.Symbol(f't{i}')*x**i for i in range(1,O))   # e'^2 with XK(e'^2)=x
sol2={}
y=ser(x*(1+t)); XX=ser(sum(XK.coeff(x,i)*y**i for i in range(1,O)))
for i in range(2,O):
    s=sp.Symbol(f't{i-1}'); e=XX.coeff(x,i).subs(sol2); sol2[s]=sp.expand(sp.solve(e,s)[0])
qy=ser(sum(q.coeff(x,i)*y**i for i in range(1,O)))
hp=ser(m-qy)                       # residual finite mass shift, as series in x
aK=ser(ev(g2,y,hp)*ser(sum((-ev(g1,y,hp))**k for k in range(O))))
e3=sp.expand(aK.coeff(x,3)); 
chk=sp.expand(e3.subs({g2[k]:G2[k] for k in g2}|{g1[k]:G1[k] for k in g1}).subs(sol2).subs(sol2))
print('K-form identity exact:',sp.expand(chk-a.coeff(x,3))==0)
z=[sp.Symbol('t1'),sp.Symbol('t2'),sp.Symbol('n1'),sp.Symbol('n2')]
hh=sp.Symbol('n1')*x+sp.Symbol('n2')*x**2
aa=sp.expand(ser(ev(g2,ser(x*(1+t)),hh)*ser(sum((-ev(g1,ser(x*(1+t)),hh))**k for k in range(O)))).coeff(x,3)); print('a3 in K atoms:',aa)
print('t1=',sol2[sp.Symbol('t1')],' t2=',sol2[sp.Symbol('t2')].subs(sol2))
# 4. soft atoms: K_1,K_2 share the soft factor exp-type: (1+K1)=(1+J1)*E, K2=J2*E, E=1+s1 x+s2 x^2+... at every h
s=sum(sp.Symbol(f's{i}')*x**i for i in range(1,O))
print('soft atoms drop out:', sp.expand(ser((1+s)*ev(f2,x,m)*ser(sum((-(ser((1+s)*(1+ev(f1,x,m)))-1))**k for k in range(O))))-a)==0)
