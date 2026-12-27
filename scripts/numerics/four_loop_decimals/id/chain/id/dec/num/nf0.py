"""Normal form of the system at an end; arguments: end, order."""
import store,sys,time; import flint as fl; t0=time.time(); at,KF=int(sys.argv[1]),int(sys.argv[2])
N,names,g,D,Nm=store.load(open('sysy.json','r')); n=N; Q=fl.fmpq; Mat=fl.fmpq_mat
rev=lambda c:[int(a) for a in fl.fmpz_poly(c)(fl.fmpz_poly([1,-1])).coeffs()]
E=D if at==0 else [-a for a in rev(D)]; M=dict(Nm) if at==0 else {k:rev(c) for k,c in Nm.items()}; assert E[0]==0; E=E[1:]
dg=max(len(c) for c in M.values()); Nk=[Mat(n,n,[Q(M[i,j][l]) if (i,j) in M and l<len(M[i,j]) else Q(0) for i in range(n) for j in range(n)]) for l in range(dg)]
O=Mat(n,n); A=[]
for k in range(KF):
    r=Nk[k] if k<dg else O
    for l in range(1,min(k,len(E)-1)+1): r=r-A[k-l]*Q(E[l])
    A.append(r*Q(1,E[0]))
def mk(f): return Mat(n,n,[f(i,j) for i in range(n) for j in range(n)])
I_=mk(lambda i,j:Q(int(i==j)))
def lnull(X):
    B=fl.fmpz_mat(X.transpose().numer_denom()[0]); R,rk=B.nullspace(); c=[[int(R[i,j]) for i in range(n)] for j in range(rk)]
    L=fl.fmpz_mat(c).lll() if rk>1 else fl.fmpz_mat(c); o=[]
    import math
    for r in L.tolist(): h=math.gcd(*map(int,r)); o.append([int(x)//h for x in r])
    return o
T=[]; ev=[]
for h in range(-12,40):
    X=A[0]-I_*Q(h)
    if X.rank()==n: continue
    Y=X; chain=[lnull(Y)]
    while (Y*X).rank()<Y.rank(): Y=Y*X; chain.append(lnull(Y))
    basis=[]
    for lev in chain:
        for v in lev:
            if fl.fmpz_mat(basis+[v]).rank()==len(basis)+1: basis.append(v)
    T+=basis; ev+=[h]*len(basis)
print('exponents',{h:ev.count(h) for h in sorted(set(ev))},'number',len(T),flush=True); assert len(T)==n
Tm=Mat(n,n,[Q(x) for r in T for x in r]); Ti=Tm.inv(); R=[Tm*a*Ti for a in A]; nil=R[0]-mk(lambda i,j:Q(ev[i]) if i==j else Q(0)); assert all(nil[i,j]==0 for i in range(n) for j in range(n) if ev[i]!=ev[j])
mx=max(ev)-min(ev); P=[I_]; Nr={}
for k in range(1,KF):
    rhs=O
    for a in range(k):
        rhs=rhs-P[a]*R[k-a]
        if a and k-a in Nr: rhs=rhs+Nr[k-a]*P[a]
    cur=O; X=mk(lambda i,j:Q(0) if ev[i]-ev[j]==k else rhs[i,j]/(k+ev[j]-ev[i])); tot=O; NN=mk(lambda i,j:-rhs[i,j] if ev[i]-ev[j]==k else Q(0)); cur=X; it=0
    while cur!=O:
        tot=tot+cur; b=nil*cur-cur*nil; assert all(b[i,j]==0 for i in range(n) for j in range(n) if ev[i]-ev[j]==k) or True
        NN=NN+mk(lambda i,j:-b[i,j] if ev[i]-ev[j]==k else Q(0)); cur=mk(lambda i,j:Q(0) if ev[i]-ev[j]==k else b[i,j]/(k+ev[j]-ev[i])); it+=1; assert it<40
    P.append(tot)
    if NN!=O: Nr[k]=NN; assert k<=mx
    if k%20==0: print('order',k,'%.0fs'%(time.time()-t0),flush=True)
Lam=nil
for k in Nr: Lam=Lam+Nr[k]
q=Lam; m=1
while q!=O: q=q*Lam; m+=1
print('resonant orders',{k:sum(1 for x in v.entries() if x!=0) for k,v in Nr.items()},'nilpotent of order',m,flush=True)
S=[p*Tm for p in P]
def chk(k):
    r=S[k]*Q(k)
    for a in range(k+1): r=r+S[a]*A[k-a]
    r=r-mk(lambda i,j:Q(ev[i]) if i==j else Q(0))*S[k]-nil*S[k]
    for a,v in Nr.items():
        if a<=k: r=r-v*S[k-a]
    return r==O
print('equation at orders',{k:chk(k) for k in (0,1,2,3,7,12,20,KF-1)},flush=True)
S0i=S[0].inv(); U=[S0i]
for k in range(1,KF):
    r=O
    for a in range(1,k+1): r=r+S[a]*U[k-a]
    U.append(-(S0i*r))
print('inverse','%.0fs'%(time.time()-t0),flush=True)
hb=lambda X:max(max(abs(int(z.p)).bit_length(),int(z.q).bit_length()) for z in X.entries())
odd=lambda q:(lambda q:q>>((q&-q).bit_length()-1))(int(q)); from math import lcm
for nm,X in (('S',S),('U',U)):
    print(nm,'bits at orders',{k:hb(X[k]) for k in (0,1,5,10,20,30,KF-1) if k<KF},'nonzero entries',sum(any(x[i,j]!=0 for x in X) for i in range(n) for j in range(n)))
    for K in (24,32,40):
        o=[1]*n; two=0
        for k in range(min(K,KF)):
            for i in range(n):
                for j in range(n):
                    z=X[k][i,j]; a=i if nm=='S' else j; o[a]=lcm(o[a],odd(z.q)); q_=int(z.q); two=max(two,(q_&-q_).bit_length()-1)
        print('   odd common denominators of the','rows' if nm=='S' else 'columns','below order',K,'bits',[x.bit_length() for x in o],'power of 2',two)
s=lambda X:[[str(z) for z in x.entries()] for x in X]
store.dump(dict(at=at,ev=ev,S=s(S),U=s(U),nil=s([nil])[0],N={k:s([v])[0] for k,v in Nr.items()},m=m),open('nf_%d.json'%at,'w'))
