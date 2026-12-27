"""Numerical solution along the panels (chain); argument: bits."""
import sys,store,math; import flint as fl; from flint import arb,arb_mat,arb_poly,ctx; from fractions import Fraction as Fr
PB=int(sys.argv[1]); ctx.prec=PB+400
N,names,g,D,Nm=store.load(open('sysy.json','r')); lo,good,F0,u=store.load(open('init.json','r'))
PANELS=[(Fr(1,32),Fr(1,16)),(Fr(1,16),Fr(1,8)),(Fr(1,8),Fr(1,4)),(Fr(1,4),Fr(1,2)),(Fr(1,2),Fr(3,4))]+[(1-Fr(1,2**k),1-Fr(1,2**(k+1))) for k in range(2,8)]
Q=fl.fmpq; Pq=fl.fmpq_poly; z3=arb(3).zeta(); K=2*good+2
val=lambda z: Q(*map(int,(str(z)+'/1').split('/')[:2]))
def trunc(p,m): return Pq([p[i] for i in range(min(m,p.degree()+1))])
def T(i):
    y=fl.fmpz_poly([0,1]); one=fl.fmpz_poly([1]); f={'y':y,'u':one-y,'1':one-y+y*y,'2':2*one-2*y+y*y,'2-y':2*one-y,'16':16*one-16*y+y*y}; t=one
    for k,q in f.items(): t=t*q**g[k][i]
    return t
def inv1(m,e):
    r=[Q(1)]
    for k in range(m): r.append(r[-1]*Q(e-k)*Q(-1)/(k+1))
    return Pq(r)
def ser(c,i):
    tot=Pq([]); t=Pq(T(i)); v=next(k for k in range(t.degree()+1) if t[k]!=0); t1=Pq([t[k] for k in range(v,t.degree()+1)])
    for k in range(-lo,good+1):
        a=val(F0[c][i,k])
        if a!=0: assert 2*k+v>=0; tot+=trunc(inv1(K,-k)*t1,K-2*k-v if K>2*k+v else 0)*a*Pq([0]*(2*k+v)+[1])
    return trunc(tot,K)
E0=[int(a) for a in D[1:]]
cols=[]
for c in (0,1):
    s=[ser(c,i) for i in range(N-1)]
    V=[Q(0)]*K
    t=Pq(T(0)); v=4; t1=[t[k] for k in range(4,t.degree()+1)]; q=[]
    for k in range(K-4):
        q.append((s[0][k+4]-sum((t1[l]*q[k-l] for l in range(1,min(k,len(t1)-1)+1)),Q(0)))/t1[0])
    uV=Pq(q)*Pq([1,-1]); J=Pq([0]+[uV[k]/(k+1) for k in range(K-5)]); s.append(trunc(J*Pq(T(29)),K)); cols.append(s)
KU=K-2
Gs=[arb_mat(N,1,[arb(cols[0][i][k])+z3*arb(cols[1][i][k]) for i in range(N)]) for k in range(KU)]
dg=max(len(c) for c in Nm.values()); Mm=[arb_mat(N,N,[Nm[i,j][l] if (i,j) in Nm and l<len(Nm[i,j]) else 0 for i in range(N) for j in range(N)]) for l in range(dg)]
I=arb_mat(N,N,[int(i==j) for i in range(N) for j in range(N)])
def rhs(k):
    r=arb_mat(N,1)
    for l in range(1,min(k,dg-1)+1):
        r+=Mm[l]*Gs[k-l]
        if l<len(E0): r-=Gs[k-l]*arb(E0[l]*(k-l))
    return r
for k in range(KU): 
    d=(I*arb(E0[0]*k)-Mm[0])*Gs[k]-rhs(k); assert all(x.contains(0) and float(x.rad())<1e-50 for x in d.entries()),k
print('series at 0: orders from the exact start',KU,'satisfy the recursion',flush=True)
y0=PANELS[0][0]; NN=int((PB+60)/math.log2(1/float(y0)))
for k in range(KU,NN): Gs.append((I*arb(E0[0]*k)-Mm[0]).solve(rhs(k)))
A2=lambda q: arb(q.numerator)/q.denominator
def ev(C,t):
    r=arb_mat(N,1)
    for q in reversed(C): r=r*t+q
    return arb_mat(N,1,[x.mid() for x in r.entries()])
def taylor(a,v,h,O):
    sh=lambda c: arb_poly([arb(int(x)) for x in c])(arb_poly([A2(a),A2(h)])).coeffs()
    d=sh(D); M={k:sh(c) for k,c in Nm.items()}; Mk=[arb_mat(N,N,[M[i,j][l] if (i,j) in M and l<len(M[i,j]) else 0 for i in range(N) for j in range(N)])*A2(h) for l in range(dg)]
    C=[v]; 
    for k in range(O):
        r=arb_mat(N,1)
        for l in range(min(k,dg-1)+1): r+=Mk[l]*C[k-l]
        for l in range(1,min(k,len(d)-1)+1): r-=C[k+1-l]*(d[l]*(k+1-l))
        r=r*(1/(d[0]*(k+1))); C.append(arb_mat(N,1,[x.mid() for x in r.entries()]))
    return C
v=ev(Gs,A2(y0)); start=v; out=[]
for a,b in PANELS:
    c=(a+b)/2; h=(b-a)/2; dist=min(a,1-a); r1=float(h/dist); 
    m=v; x=a
    while x<c:
        st=min(c-x,min(x,1-x)/2); C=taylor(x,m,st,PB+80); m=ev(C,arb(1)); x+=st
    ra=float(h/min(c,1-c)); C=taylor(c,m,h,int((PB+40)/-math.log2(ra))); e=ev(C,arb(-1))-v; err=max(float(abs(z).upper()) for z in e.entries()); v=ev(C,arb(1))
    P=[[int((q[i,0]*arb(2)**PB).mid().floor().unique_fmpz()) for q in C] for i in range(N)]; out.append(P)
    print('panel',a,b,'orders',len(C),'return to the left end %.1e'%err,'J(b)=',(v[29,0]/(A2(b)**3*(2-A2(b)))).str(45,radius=False),flush=True)
store.dump(dict(PB=PB,PANELS=PANELS,P=out,start=[x.str(PB//3,radius=False) for x in start.entries()]),open('chain.json','w'))
