"""class sums of the unsubtracted f3h term on the ray u_C: are the negative orders of the FULL term itself nonzero as functions? (mod p)"""
from leandef import *
import basis; from basis import *
basis.FX=lambda x:pickle.load(open('fam_h_lean.pkl','rb')); F=Fam('h'); V=F.V; E=F.full(V); at,U,FF=F.atoms(V); nm=AN[1:10]
for w in F.RAYS:
    oU=order(U,w)
    if order(FF,w)<oU: continue
    b=sum(x*y for x,y in zip(F.NU,w))-2*oU; o={k:order(at[k],w)-oU for k in nm}; al=[random.randrange(1,PR) for _ in range(6)]; e_=lambda p:sum(c*math.prod(pow(a,k,PR) for a,k in zip(al,m)) for m,c in p.items())%PR
    v={k:e_(lead(at[k],w)[1])*iv(e_(lead(U,w)[1]))%PR for k in nm}; d=random.randrange(PR); S={}
    for e,c in E.to_dict().items():
        z=b+sum(int(k)*o[n] for k,n in zip(e[1:10],nm))
        if z<=0:
            t=int(c.p)*iv(int(c.q))*pow(d,int(e[0]),PR)
            for k,n in zip(e[1:10],nm): t=t*pow(v[n],int(k),PR)%PR
            S[z]=(S.get(z,0)+t)%PR
    if S and min(S)<0: mi=min(S); print(w,'orders with monomials',sorted(S),'| sum at the lowest order nonzero as a function:',S[mi]!=0)
