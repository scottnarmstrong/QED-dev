src=open('fin3.py').read().split("\npickle.dump")[0]; exec(src)
size=lambda x: sum(int(abs(c.p)).bit_length()+int(c.q).bit_length() for c in x.n.coeffs())
W=dict(zip(TOP,w)); res_=[]
for X in TOP:
    import copy
    t=Sys({},L); t.A={i:dict(r) for i,r in s.A.items()}; t.S={i:dict(r) for i,r in s.S.items()}; t.L=s.L
    for a in TOP:
        if a!=X: t.add(a,X,q(-W[a]/W[X]))
    gg=t.A['G']; print(X,'coefficient of X in G',gg[X],'column',sum(1 for l in L if X in t.A[l]),'entries without the row X',sum(len(t.A[l]) for l in L if l!=X)); res_.append((sum(len(t.A[l]) for l in L if l!=X),X,t))
_,X,s=min(res_,key=lambda x:x[0])
# row of G' : G = c X + sum g_j F_j  -> G' = sum_j (g_j' + sum_i g_i A_ij) F_j
g=s.A['G']; h={}
for i,x in g.items(): h=radd(h,s.A[i],x); h=radd(h,{i:x.diff()})
assert X not in h and not any(X in s.A[l] for l in L)
L2=[x for x in L if x!=X]
# scaling of the functions by rationals: per prime
E_=[(i,j,r) for i in L2 for j,x in s.A[i].items() for k in (0,1,3,4) for r in [res(x,k)] if r!=0 and i!=j]
from sympy import factorint
fac={}; primes=set()
for i,j,r in E_:
    f={}
    for a,m in factorint(int(abs(r.p))).items(): f[a]=f.get(a,0)+m
    for a,m in factorint(int(r.q)).items(): f[a]=f.get(a,0)-m
    fac[i,j,r]=f; primes|=set(f)
sc={i:fmpq(1) for i in L2}
for p in sorted(primes):
    if p<2: continue
    e={i:0 for i in L2}; V=[(i,j,f.get(p,0)) for (i,j,_),f in fac.items()]
    cst=lambda i,d: sum(2*max(0,-(v+(e[a]+(d if a==i else 0))-(e[b]+(d if b==i else 0))))+max(0,(v+(e[a]+(d if a==i else 0))-(e[b]+(d if b==i else 0)))) for a,b,v in V if a==i or b==i)
    ch=True
    while ch:
        ch=False
        for i in L2:
            c0=cst(i,0); d=min(range(-8,9),key=lambda d:(cst(i,d),abs(d)))
            if cst(i,d)<c0: e[i]+=d; ch=True
    for i in L2: sc[i]=sc[i]*fmpq(p)**e[i]
A={(i,j):x*(sc[i]/sc[j]) for i in L2 for j,x in s.A[i].items()}; hh={j:x*(1/sc[j]) for j,x in h.items()}; gg={j:x*(1/sc[j]) for j,x in g.items() if j!=X}
SS={i:{j:x*sc[i] for j,x in s.S[i].items()} for i in L2}
r=[res(x,k) for x in A.values() for k in (0,1,3,4)]; print('A: denominators up to',max(x.q for x in r),'numerators up to',max(abs(x.p) for x in r),'bits',sum(size(x) for x in A.values()))
stat(A,'without G'); print('row of G: entries',len(hh),'poles',[max(x.d[k] for x in hh.values()) for k in range(5)],'deg inf',max(deginf(x) for x in hh.values()),'terms',sum(len(x.n.coeffs()) for x in hh.values()))
sv=lambda R:{i:{j:(list(map(str,x.n.coeffs())),x.d) for j,x in r.items()} for i,r in R.items()}
Am={i:{} for i in L2}
for (i,j),x in A.items(): Am[i][j]=x
Gc={}
for j,x in g.items():
    for k,y in s.S[j].items(): Gc=radd(Gc,{k:y},x)
CC={}
for i in L2:
    o={}
    for j,x in SS[i].items(): o=radd(o,F[j],x)
    CC[i]=o
Gd=basis1.G
CC['G']=unp({0:Gd})[0]
pickle.dump({'L':['G']+L2,'A':sv(Am),'h':sv({0:hh})[0],'g':sv({0:gg})[0],'X':X,'C':sv(CC)},open('st4.pkl','wb'))
