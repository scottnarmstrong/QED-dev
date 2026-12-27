"""The functional at y = 1 (w_256); arguments: 1/y distance, order."""
import store,sys,math; import flint as fl; p=2**61-1
N,names,g,D,Nm=store.load(open('sysy.json','r')); X0=fl.fmpq(1,int(sys.argv[1])); J1=int(sys.argv[2]); KL=4; J0=0
rev=lambda c:[int(a) for a in fl.fmpz_poly(c)(fl.fmpz_poly([1,-1])).coeffs()]
E=[-a for a in rev(D)]; M={k:rev(c) for k,c in Nm.items()}
assert E[0]==0; E=E[1:]; n=N; ks=range(KL+1); J0=-2
idx=lambda i,k,j:((j-J0)*(KL+1)+k)*n+i; nv=n*(KL+1)*(J1-J0+1); rows=[]
for j in range(J0,J1+1):
    for k in ks:
        for i in range(n):
            r={}
            for l,c in enumerate(E):
                q=j-l
                if q>=J0 and c:
                    a=idx(i,k,q); r[a]=r.get(a,0)+c*q
                    if k+1<=KL: a=idx(i,k+1,q); r[a]=r.get(a,0)+c*(k+1)
            for b in range(n):
                for l,c in enumerate(M.get((i,b),[])):
                    q=j-l
                    if q>=J0 and c: a=idx(b,k,q); r[a]=r.get(a,0)-c
            rows.append({a:c for a,c in r.items() if c})
A=fl.nmod_mat(len(rows),nv,[0]*(len(rows)*nv),p)
for a,r in enumerate(rows):
    for b,c in r.items(): A[a,b]=c%p
R,rk=A.rref(); print('formal solutions',nv-rk)
def piv(R,rk):
    o=[];c=0
    for r in range(rk):
        while not int(R[r,c]): c+=1
        o.append(c)
    return o
pc=piv(R,rk); free=[c for c in range(nv) if c not in set(pc)]
At=A.transpose().rref(); pr=piv(At[0],At[1])
SQ=fl.fmpz_mat(rk,rk,[rows[a].get(c,0) for a in pr for c in pc]); RH=fl.fmpz_mat(rk,len(free),[-rows[a].get(c,0) for a in pr for c in free]); Z=SQ.solve(RH)
pos={c:r for r,c in enumerate(pc)}; fr={c:r for r,c in enumerate(free)}
val=lambda a,b: Z[pos[a],b] if a in pos else fl.fmpq(int(fr[a]==b))
print('free',[( names[c%n],c//n%(KL+1),c//n//(KL+1)+J0) for c in free])
from flint import arb,arb_mat,ctx; ctx.prec=600; x=arb(X0); lg=x.log()
Phi=arb_mat(n,n,[sum((arb(val(idx(i,k,j),b))*x**j*lg**k for j in range(J0,J1+1) for k in ks),arb(0)) for i in range(n) for b in range(n)])
lead=arb_mat(1,n,[arb(val(idx(29,0,0),b)) for b in range(n)]); w=lead*Phi.inv()
print('J orders below 0 or logs at x^0 (functionals not zero):',[ (j,k) for j in range(J0,1) for k in ks if any(val(idx(29,k,j),b)!=0 for b in range(n))])
l2=lambda z: float(z.mid().log()/arb(2).log()) if abs(z)>0 else None
print('x0',X0,'log2 |w_i|:',[(names[i],round(l2(abs(w[0,i])),1)) for i in range(n)])
store.dump([str(w[0,i].mid().str(80,radius=False)) for i in range(n)],open('w_%s.json'%sys.argv[1],'w'))
