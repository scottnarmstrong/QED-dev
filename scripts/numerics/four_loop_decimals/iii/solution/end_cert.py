"""Data for the kernel check of the end rows (QED/Quadrature/EndRowCheck.lean) and all its tests in Python first.
U_i = z^p_i Y_i, p = h for G and K, 0 for F:  z U' = M U, M_il = N_il / D_i, C_i D_i = E, all integer polynomials.
Rows of the chain k: z^-h sum_j L^j q_kj(z)/Delta_k.   usage: end_cert.py end which m1 mex bits kappa S"""
import sys; import pickle
from endrows import *
from endrows import widen
from flint import fmpz,fmpz_poly,fmpq_poly
import math,pickle,time
from place import STORE as SP
def system(end):
    """list of rows (D, {l: N}) as integer polynomials, and p, h"""
    P,Rr=(fmpq_poly([32,8]),fmpq_poly([0,1])) if end=='inf' else (fmpq_poly([0,0,6]),fmpq_poly([13,0,3]))
    W=P.derivative()*Rr-P*Rr.derivative(); z=fmpq_poly([0,1]); n=N+1+(end=='inf'); h=3 if end=='inf' else 4
    p=[h]+[0]*N+([h] if end=='inf' else [])
    def hom(l,d):
        s=fmpq_poly([0]); 
        for k,c in enumerate(l):
            if c: s+=c*P**k*Rr**(d-k)
        return s
    rows=[]
    for i in range(n):
        if i<=N:
            den=[[-q,1] for q,e in zip(pol,AE[i]) for _ in range(e)]; ak=D['ak'][i]; ent={j:x for j,x in enumerate(D['am'][i]) if x and any(x)}
        else: den=[[0,1],[0,1],[-4,1]]; ak=3; ent={0:[-8,-2,1],n-1:[0,-6]}
        d=max([len(den)]+[len(x)-1 for x in ent.values()]); dh=fmpq_poly([ak])*Rr**(d-len(den))
        for f in den: dh*=hom(f,1)
        dh*=Rr*Rr; fr={}
        for l,x in ent.items():
            a=z*W*hom(x,d); b=dh; s=p[i]-p[l]
            if s>=0: a*=z**s
            else: b*=z**(-s)
            fr[l]=(a,b)
        if p[i]: 
            a,b=fr.get(i,(fmpq_poly([0]),fmpq_poly([1]))); fr[i]=(a+p[i]*b,b)
        L=fmpq_poly([1]); red={}
        for l,(a,b) in fr.items():
            if a==0: continue
            g=a.gcd(b); a=a//g; b=b//g; c=b(0); assert c!=0,(i,l); a=a*(1/c); b=b*(1/c); red[l]=(a,b); L=L*b//L.gcd(b); L=L*(1/L(0))
        out={l:a*(L//b) for l,(a,b) in red.items()}; den=fmpz(1)
        for x in [L]+list(out.values()):
            q=x.denom(); den=den*q//den.gcd(q)
        cv=lambda x: [int((c*den).p) for c in x.coeffs()]
        dn=cv(L); en={l:cv(a) for l,a in out.items()}; dn+=[0]*(max(map(len,en.values()),default=0)-len(dn)); rows.append((dn,en))   # padded
    return rows,p,h
def lmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def homL(u,m,l,d):
    """coefficients in y of sum c_k (u+y)^k m^(d-k)"""
    r=[]
    for k in range(len(l)-1,-1,-1):
        s=[0]*(len(r)+1)
        for i,x in enumerate(r): s[i]+=u*x; s[i+1]+=x
        s[0]+=l[k]*m**(d-k); r=s
    return r
upL=lambda r: sum(map(abs,r)); lowL=lambda r: max(0,r[0]-sum(map(abs,r[1:]))) if r else 0
WS=40
def weights(rows,p,S,kappa):
    import numpy as np
    n=len(rows); best=np.zeros((n,n))
    for i,(d,e) in enumerate(rows):
        dg=max([len(d)]+[len(x) for x in e.values()])-1
        for t in range(S):
            lo=lowL(homL(2*t+1,2*S,d,dg)); assert lo>0,(i,t)
            for l,x in e.items(): best[i,l]=max(best[i,l],float(Fraction(upL(homL(2*t+1,2*S,x,dg)),lo)))
    k0=max(abs(np.linalg.eigvals(best))); w=np.linalg.solve(kappa*np.eye(n)-best,np.ones(n)); assert (w>0).all(),k0
    w=w/w.min(); w=[math.ceil(x*2**WS) for x in w]
    for i,(d,e) in enumerate(rows):   # the test rowTest of the Lean file
        for t in range(S):
            assert sum(upL(homL(2*t+1,2*S,x,len(d)))*w[l] for l,x in e.items())<=kappa*w[i]*lowL(homL(2*t+1,2*S,d,len(d))),(i,t)
            assert all(len(x)<=len(d) for x in e.values())
    return k0,w
def stair(c,chunk=8):
    c=list(c)
    while c and c[-1]==0: c.pop()
    out=[]
    for i in range(0,len(c),chunk):
        q=c[i:i+chunk]; a=max(max(abs(x) for x in q).bit_length()+1,1); out.append((a,len(q),sum((x+(1<<(a-1)))<<(a*k) for k,x in enumerate(q))))
    return out
def build(end,which,m1,mex,bits,kappa,S,relax=True):
    rows,p,h=system(end); n=len(rows); kk=3; t0=time.time()
    k0,w=weights(rows,p,S,float(kappa)); print(end,'n',n,'h',h,'spectral radius with',S,'pieces',round(k0,3),'kappa',kappa,'weights to 2^%.1f'%(math.log2(max(w))-WS),'degrees',max(len(d) for d,_ in rows),max(len(x) for _,e in rows for x in e.values()),flush=True)
    E=fmpz_poly([1])
    for d,_ in rows:
        d=fmpz_poly(d); g=E.gcd(d); E=E*(d//g)
    if E(0)<0: E=-E
    print(" E", [str(f) for f in E.factor()[1]], E.factor()[0], [float(E(1))])
    cof=[[int(c) for c in (E//fmpz_poly(d)).coeffs()] for d,_ in rows]; E=[int(c)<<12 for c in E.coeffs()]; cof=[[x<<12 for x in c] for c in cof]
    for (d,_),c in zip(rows,cof): assert fmpz_poly(lmul(c,d))==fmpz_poly(E)
    SE=S; de=len(E); v=min(Fraction(lowL(homL(2*t+1,2*SE,E,de)),(2*SE)**de) for t in range(SE)); v=math.floor(v); assert v>0; print(' E degree',de,'v',v)
    Kmax=math.ceil(h+kappa); muE=math.floor(kk+h+kappa)+1
    ctx.prec=bits+400; e=End(end)
    X,nn=primal(e,-1 if end=='inf' else 0,Kmax+8); Psi,_,h2=adjoint(e,m1,mex); assert h2==h and nn==n
    C=None
    for m,y in Psi.items():
        if -m in X and m<=mex and 0 in y and 0 in X[-m]: z=widen(y[0],n,True)*X[-m][0]; C=z if C is None else C+z
    Ci=C.inv(); chains=[]
    for k in range(-kk,muE-kk):
        c=X.get(k,{}).get(0) if k in X else None
        if c is None: continue
        c=fmpq_mat([[c[which,b] for b in range(n)]])*Ci
        if zero(c): continue
        hp=k<=0; s=Fraction(1,2)+max(0,-k) if not (relax and k>0) else Fraction(1,2)-k
        mu=math.ceil(kappa+h+Fraction(1,2)+s); q={}  # q[j][i]=list
        for m,y in Psi.items():
            if not hp and m+h-0>=mu+h: continue
            cc=c if m<=mex else arb_mat(c)
            for j,z in y.items():
                r=cc*widen(z,n,True)
                for i in range(n):
                    ix=m+h-p[i]
                    if ix<0: assert r[0,i]==0; continue
                    if not hp and ix>=mu: continue
                    if m>mex or r[0,i]!=0: q.setdefault(j,{}).setdefault(i,{})[ix]=r[0,i]
        # denominator from the exact orders
        dl=fmpz(1)
        for a in q.values():
            for b in a.values():
                for ix,x in b.items():
                    if ix<mu and isinstance(x,fmpq): dl=dl*x.q//dl.gcd(x.q)
        assert mex+h-h>=mu+0 or not hp or mex>=mu
        if hp:   # rounding of column i to 2^-(bits + log w_i)
            top=bits+max(x.bit_length() for x in w)-WS+19; ex2=max(0,top-int(dl).bit_length()); 
        else: ex2=0
        Dl=int(dl)<<ex2; Q={}
        for j,a in q.items():
            for i,b in a.items():
                l=[0]*(max(b)+1); g=1
                if hp: g=1<<max(0,int(Dl).bit_length()-(bits+w[i].bit_length()-WS+17))
                for ix,x in b.items():
                    if ix<mu: y=x*Dl; assert y.q==1; l[ix]=int(y.p)
                    else:
                        y=(x*Dl if isinstance(x,fmpq) else x*arb(fmpz(Dl))); y=int((arb(y)/g).mid().floor().unique_fmpz()) if not isinstance(y,fmpq) else int((y.p//(y.q*g)))
                        l[ix]=y*g
                while l and l[-1]==0: l.pop()
                if l: Q.setdefault(j,{})[i]=l
        if not Q: continue
        chains.append(dict(k=k,D=Dl,mu=mu,q=Q,s=s))
    return dict(end=end,rows=rows,cof=cof,E=E,v=v,SE=SE,S=S,w=w,p=p,h=h,kk=kk,kappa=kappa,muE=muE,chains=chains,which=which,n=n)
def check(B):
    n,h,E=B['n'],B['h'],B['E']; el=upL(E); col=[{} for _ in range(n)]
    for i,(d,e) in enumerate(B['rows']):
        for l,x in e.items(): col[l][i]=lmul(B['cof'][i],x)
    def cadd(r,a,b,f=1):
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b): r[i+j]+=f*x*y
    tot=0; dig=0
    for c in B['chains']:
        J=max(c['q'])+1; mu=c['mu']; L=max(len(l) for a in c['q'].values() for l in a.values()); res=[0]*n; bad=0
        for j in range(J):
            for l in range(n):
                q=c['q'].get(j,{}).get(l,[]); q1=c['q'].get(j+1,{}).get(l,[]); u=[0]*L
                for ix,x in enumerate(q): u[ix]+=(ix-h)*x
                for ix,x in enumerate(q1): u[ix]+=(j+1)*x
                r=[0]*(L+40); cadd(r,E,u)
                for i,x in col[l].items(): cadd(r,x,c['q'].get(j,{}).get(i,[]))
                if any(r[:mu]): bad+=1
                res[l]=max([res[l]]+[abs(x) for x in r])
        c['e']=[x.bit_length() for x in res]; N_=L+len(E)+12; c['N']=N_; c['J']=J
        err=sum(Fraction(N_*2**a*w,c['D']*B['v']) for a,w in zip(c['e'],B['w']) if a)*4300
        txt=sum(len(str(t)) if 0 else (a*b)/3.32+8 for y in c['q'].values() for l in y.values() for a,b,t in stair(l)); tot+=txt
        print('  k',c['k'],'J',J,'mu',mu,'len',L,'Delta 2^%d'%c['D'].bit_length(),'columns with low residual',bad,'error 2^%.1f'%(math.log2(err) if err else -999),'KB %.0f'%(txt/1e3),'biggest coefficient 2^',max(abs(x) for y in c['q'].values() for l in y.values() for x in l).bit_length(),flush=True)
    # expansion
    Dl=1
    for c in B['chains']: Dl=Dl*c['D']//math.gcd(Dl,c['D'])
    bad=0
    for i in range(n):
        r=[0]*400; 
        if i==B['which']: r[B['kk']]=Dl
        for c in B['chains']:
            for ix,x in enumerate(c['q'].get(0,{}).get(i,[])): r[ix+c['k']+B['kk']]-=Dl//c['D']*x
        if any(r[:B['muE']]): bad+=1; print('   expansion fails at',i,[ix for ix in range(B['muE']) if r[ix]])
    B['lcm']=Dl; print('  expansion: order',B['muE'],'bad',bad,'lcm 2^%d'%Dl.bit_length(),'total MB %.3f'%(tot/1e6))
if __name__=='__main__':
    a=sys.argv; B=build(a[1],int(a[2]),int(a[3]),int(a[4]),int(a[5]),Fraction(a[6]),int(a[7])); check(B); pickle.dump(B,open(SP+f'cert_{a[1]}.pkl','wb'))
