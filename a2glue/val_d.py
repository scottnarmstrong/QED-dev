"""f2b and f2a interior integrals and the regulated a2, d=4. scale integral analytic; f2b by 3-dim trapezoid in logs, f2a by quasi Monte Carlo.
regulators: exp(-E) -> sum over photons of exp(-E - l0 a0 - l1 a1). lam,Lam arguments; none -> (0,inf)."""
import sys,math,numpy as np
import dens; import mpmath as mp; mp.mp.dps=30
DD_=float(__import__('os').environ.get('DIM','4')); PP=DD_/2; D=dens.Dens(DD_); f_=lambda t:{k:float(mp.re(v)) for k,v in t.items() if v!=0}
G=f_(D.G); P={k:f_(v) for k,v in D.P.items()}; I=f_(D.I); D3=f_(D.D3); cD=f_(D.cD); N=8*(DD_-1)*(DD_-2)
def Lp(terms,regs,a0,a1):   # terms: list of (q, coefficient array, E): sum c Gamma(q) sum_reg sign/(E+..)^q
    t=0.
    for q,c,E in terms:
        for sg,l0,l1 in regs: t=t+sg*c*math.gamma(q)*(E+l0*a0+l1*a1)**(-q)
    return t
def regs(lam,Lam):
    if lam is None: return [(1,0.,0.)]
    s=[(1,lam**2),(-1,Lam**2)]; return [(p*q,x,y) for p,x in s for q,y in s]
def fb(a,b,f,e,rg):   # (a,e) inner photon a1, outer b=a0 ; homogeneous measure: d^4alpha = rho^3
    w=1/(a+e); x=e*w; dl=a*x; Ein=e*x; pf=e*f*f/2*w**PP/N; T=[]
    def add(Pc,n,m,F,Eblk,sg):  # degree: e f^2 (3) + 4 params -w^2(2) - r^2 (2) - n -k
        r=1/(b+F); y=F*r; by={}
        for (k,l),c in Pc.items(): by.setdefault(k,[]).append((l,c))
        for k,L in by.items(): T.append((7-2*PP-n-k,sg*pf*w**n*x**m*r**(PP+k)*sum(c*y**l for l,c in L),F*y+Eblk))
    for (n,m),Pc in P.items():
        add(Pc,n,m,f+dl,Ein,1)
        if n==1: add(Pc,1,m,f,a,-1)
    for (n,m),c in cD.items():
        if c:
            add(D3,n,m,f,Ein,-c)
            if n==1: add(D3,1,m,f,a,c)
    for n,m,c in ((0,1,4.),(0,2,2*DD_-6),(0,3,2-DD_),(1,0,2.),(1,1,(DD_**2-4)/2)): add(I,n,m,f,Ein,-c)
    for m,c in ((0,2.),(1,(DD_**2-4)/2)): add(I,1,m,f,a,c)
    return Lp(T,rg,b,a)
def fa(a0,a1,e3,e4,e5,rg):
    S=a0+e3; tA=a1+e4+e5; sp=a1+e5; tB=a0+e3+e4; U=tA*S+e4*sp; y0=(e3*tA+e4*a1)/U; y1=(e5*tB+e4*a0)/U; E0=(e3+e4)*y0+(e4+e5)*y1; pf=e3*e4*e5/N; v=(tA/U,-e4/U,tB/U,y0,y1); pw=[[np.ones_like(a0)] for _ in v]; T=[]
    for q,z in zip(pw,v):
        for _ in range(6): q.append(q[-1]*z)
    by={}
    for k,c in G.items(): by[k[0]+k[1]+k[2]]=by.get(k[0]+k[1]+k[2],0)+c*pw[0][k[0]]*pw[1][k[1]]*pw[2][k[2]]*pw[3][k[3]]*pw[4][k[4]]
    for n,c in by.items(): T.append((8-2*PP-n,pf*U**-PP*c,E0))
    CA=float(mp.re(D.CA)); h=lambda y:y-(DD_-2)/2*y*y
    T.append((5-2*PP,-pf*CA*(S*tA)**-PP*tA**-3*h(e3/S),a1+e3*e3/S)); T.append((5-2*PP,-pf*CA*(sp*tB)**-PP*tB**-3*h(e5/sp),a0+e5*e5/sp))
    return Lp(T,rg,a0,a1)
def Ib(rg,h=.5,R=30):
    g=np.arange(-R,R+h/2,h); X,Y=np.meshgrid(g,g,indexing='ij'); s=0
    for z in g:
        m=np.maximum(np.maximum(np.maximum(X,Y),z),0); a,b,f,e=[np.exp(q-m) for q in (X+.13,Y,z+0*X,0*X)]
        val=fb(a,b,f,e,rg)*a*b*f*e; val[~np.isfinite(val)]=0; s+=val.sum()
    return s*h**3
def Ia(rg,m=20,seeds=4,R=1.6):
    from scipy.stats import qmc
    r=[]
    for sd in range(seeds):
        u=qmc.Sobol(4,seed=sd).random_base2(m); u=np.clip(u,1e-12,1-1e-12)
        z=R*np.log(u/(1-u)); J=np.prod(R/(u*(1-u)),1); mx=np.maximum(z.max(1),0); L=np.concatenate([z,np.zeros((len(z),1))],1)-mx[:,None]
        L=L[:,[0,1,2,4,3]]; al=np.exp(L).T; q=fa(*al,rg)*np.exp(L.sum(1))*J; bad=~np.isfinite(q); q[bad]=0; r.append(q.mean())
    return np.mean(r),np.std(r)/math.sqrt(seeds-1)
def Ia_lat(rg,h=.8,R=26,sh=.17):
    g=np.arange(-R,R+h/2,h)+sh; X,Y,Z=np.meshgrid(g,g,g,indexing='ij'); s=0; O=0*X
    for w in g:
        W=O+w; m=np.maximum(np.maximum(np.maximum(X,Y),np.maximum(Z,W)),0); al=[np.exp(q-m) for q in (X,Y,Z,W,O)]; al=[al[0],al[1],al[2],al[4],al[3]]
        with np.errstate(all='ignore'): v=fa(*al,rg)*al[0]*al[1]*al[2]*al[3]*al[4]
        v[~np.isfinite(v)]=0; s+=v.sum()
    return s*h**4
def one(lam,Lam):   # j1, F regulated by quadrature in y (ASSEMBLY 3.1)
    q=lambda f:float(mp.quad(f,[0,lam**2,lam,.1,.5,.9,1-1/Lam,1-1/Lam**2,1])) ; Q=lambda s,y:y*y+s*s*(1-y); DD=lambda y:1/Q(lam,y)-1/Q(Lam,y)
    F=4*q(lambda y:y*y*(1-y)*DD(y)); j=2*q(lambda y:y*mp.log(Q(Lam,y)/Q(lam,y)))-math.log((1+Lam**2)/(1+lam**2))+2*q(lambda y:y*y*(2+y)*DD(y)); return j,F
if __name__=='__main__':
    lam=float(sys.argv[1]) if len(sys.argv)>1 else None; Lam=float(sys.argv[2]) if lam else None; rg=regs(lam,Lam)
    b1,b2=Ib(rg,.6),Ib(rg,.45); hh=float(sys.argv[3]) if len(sys.argv)>3 else .8; a0_,a=Ia_lat(rg,1.0),Ia_lat(rg,hh); ea=abs(a-a0_); j,F=one(lam,Lam) if lam else (4.5,2.)
    print('lam,Lam',lam,Lam,'I_b %.7f %.7f'%(b1,b2),'I_a %.6f +- %.1e'%(a,ea),'j1 %.8f F %.8f'%(j,F),'a2 = %.6f'%(a+b2-j*F))
