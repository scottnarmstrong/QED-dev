"""Fast d=4 version of dens.Den (python-flint); same cache as dens4."""
from dens4 import *
from flint import fmpz_mpoly_ctx, Ordering
import math,time
def build(g,k):
    from tr import fit,p,geom
    from dens import merged
    kind,ins,suf=NAME[k]; name=f'F{g}{suf}'; ok=False; t0=time.time()
    for pad in (0,1,2):
        for fac in ((pow(2,-1,p),1) if kind=='S' else (1,)):
            ok,Sc,N,r=fit(g,kind,ins,4,name,pad=pad,fac=fac)
            if ok: break
        if ok: break
    assert ok,name; print(name,'fit',pad,len(Sc),round(time.time()-t0,1),flush=True)
    T={l:int(v.subs(sp.Symbol('d'),4)) if hasattr(v,'subs') else int(v) for l,v in merged(g,name,{l:sp.Integer(v) for l,v in Sc.items()}).items()}
    for v in T.values(): assert isinstance(v,int)
    T={l:v for l,v in T.items() if v}
    V,m2,z,nl=geom(g); NV=len(V); nu=[max(0,max(l[i] for l in T)) for i in range(NV)]; L=[i for i in range(NV) if nu[i]]
    ctx=fmpz_mpoly_ctx.get([f'a{i}' for i in range(NV)],Ordering.degrevlex); al=ctx.gens(); O=ctx.from_dict({})
    A=[[sum((al[i]*(V[i][p]*V[i][q]) for i in range(NV)),O) for q in range(nl)] for p in range(nl)]
    b=[sum((al[i]*(V[i][p]*V[i][nl]) for i in range(NV)),O) for p in range(nl)]; c=sum((al[i]*(m2[i]-V[i][nl]**2) for i in range(NV)),O)
    if nl==1: U=A[0][0]; F=c*U+b[0]**2
    else: U=A[0][0]*A[1][1]-A[0][1]**2; F=c*U+(A[1][1]*b[0]**2-2*A[0][1]*b[0]*b[1]+A[0][0]*b[1]**2)
    dU=[U.derivative(i) for i in range(NV)]; dF=[F.derivative(i) for i in range(NV)]; one=O+1; memo={}
    def red(P,m):
        while m>0:
            q,r=divmod(P,U)
            if r!=0: break
            P=q; m-=1
        return P,m
    def der(e):
        if e in memo: return memo[e]
        if not any(e): r=(one,0)
        else:
            i=next(i for i in range(NV) if e[i]); q=list(e); q[i]-=1; Pn,m=der(tuple(q))
            r=red(-Pn.derivative(i)*U**2+(2+m)*Pn*dU[i]*U+Pn*(dF[i]*U-F*dU[i]),m+2)
        memo[e]=r; return r
    parts=[]
    for l,v in T.items(): Pn,m=der(tuple(nu[i]-l[i] for i in range(NV))); parts.append((Pn*(v*(-1)**(sum(l)%2)),m))
    mm=max(m for _,m in parts); N=sum((Pn*U**(mm-m) for Pn,m in parts),O)
    kill=lambda P:ctx.from_dict({e:c for e,c in P.to_dict().items() if all(e[i]==0 for i in range(NV) if i not in L)})
    N,U,F=kill(N),kill(U),kill(F); N,mm=red(N,mm); f=lambda P:{tuple(map(int,e)):float(int(c)) for e,c in P.to_dict().items()}
    d=dict(N=f(N),U=f(U),F=f(F),mm=mm,g=math.prod(math.factorial(nu[i]-1) for i in L),nu=nu,L=L,fit=(pad,len(Sc)))
    pickle.dump(d,open(W+f'd4_{g}_{k}.pkl','wb')); print(g,k,'nu',nu,'L',L,'mm',mm,'g',d['g'],'terms',len(N.to_dict()),round(time.time()-t0,1),flush=True)
if __name__=='__main__':
    for a in sys.argv[1:]: build(*a.split(':'))
