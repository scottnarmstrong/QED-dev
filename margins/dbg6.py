exec("def solve"+open("dbg2.py").read().split("def solve")[1].split("rng=random.Random(3)\nfor")[0])
exec(open('chk2.py').read().split("def one(")[0])
F=setE('j');V,m2=geom(F);V=[[-z for z in v] if v[3]==-1 else v for v in V];M=merged(F)
con=lambda X:sum(met[a]*mm(g[a],X,g[a]) for a in range(4))%p
rows=[]
rng=random.Random(9)
for t in range(8):
    k=[[rng.randrange(p) for _ in range(4)] for _ in range(3)]+[[1,0,0,0]]
    mom=[[sum(V[i][r]*k[r][m] for r in range(4))%p for m in range(4)] for i in range(9)]
    D=[(dot(v,v)-m2[i])%p for i,v in enumerate(mom)]
    S=[(sl(mom[q])+E4)*inv(D[q])%p for q in (3,4,5)]; H=(E4+g[0])%p; ph=inv(D[0]*D[1]*D[2])
    # dual: value and first-order part in transfer; slots (in,out)
    # full line with vertex: sum over insertion via product rule with nilpotent marks
    def full(mu,a):
        # elements: (X, dX) with vertex inserted or not. A(no vertex), dA; B(vertex), dB
        # transfer enters: before vertex -q/2, after +q/2
        P=[((s),mm(s,g[a],s)) for s in S]; h=inv(2)
        # incoming S: +1/2 S g S ; outgoing: -1/2 S g S
        In=[(s,h*d%p) for s,d in P]; Out=[(s,(-h)%p*d%p) for s,d in P]
        def m2_(x,y): return (mm(x[0],y[0]),(mm(x[1],y[0])+mm(x[0],y[1]))%p)
        def con2(x): return (con(x[0]),con(x[1]))
        def ad(x,y): return ((x[0]+y[0])%p,(x[1]+y[1])%p)
        gm=(g[mu],0*g[mu])
        # build nested rainbow from inside: Sin (all incoming), Sout, Vtx
        si=con2(In[2]); so=con2(Out[2]); v=con2(m2_(Out[2],m2_(gm,In[2])))
        for q in (1,0):
            i,o=In[q],Out[q]
            v2=ad(ad(m2_(o,m2_(v,i)),m2_(m2_(o,m2_(gm,i)),m2_(si,i))),m2_(m2_(o,so),m2_(o,m2_(gm,i))))
            si=con2(m2_(i,m2_(si,i))); so=con2(m2_(o,m2_(so,o))); v=con2(v2)
        return v
    y=[0]*3
    for mu in range(4):
        for a in (1,2,3):
            v0,w=full(mu,a); B=(gl[mu]@g[a]-g[a]@gl[mu])%p
            y[0]+=tr(mm(mm(H,B,H),w)); y[1]+=tr(mm((mm(H,B,g[a])-mm(g[a],B,H))%p,v0))
        y[2]+=tr(mm(H,gl[mu],H,v0))
    y=[v*ph%p for v in y]
    lab=0
    for l,c in M.items():
        t_=ev(c,4)%p
        for q,e in zip(D,l): t_=t_*pow(q if e<=0 else inv(q),abs(e),p)%p
        lab=(lab+t_)%p
    rows.append(y+[lab])
a,b,c=solve(rows,3);print(a,[(v+p//2)%p-p//2 for v in b],c)
