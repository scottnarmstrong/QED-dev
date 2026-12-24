import sys; from eng import *; import time
def fd1(f,h=.03):  # 8th order first derivative at 1
    c=[4/5,-1/5,4/105,-1/280]; return sum(ci*(f(1+(i+1)*h)-f(1-(i+1)*h)) for i,ci in enumerate(c))/h
def run(lam,Lam,n2=32,n1=80,verbose=True):
    R1=smooth(n1,2); Ra=smooth(n2,1); Rb=smooth(n2,2)
    rl={1:R1,'a':Ra,'b':Rb}
    v=lambda wh,L,ins=(),M=1.,s=1.: sum(val(wh,sk,lam*s,Lam*s,ins,M,rule=rl[sk]) for sk in ((1,) if L==1 else ('a','b')))
    def Sz(L,ins,dimn): # Sigma(pslash=z) for internal mass 1
        return lambda z: z**dimn*v('S',L,ins,1/z,1/z)
    o={}
    # ---------- side A: explicit counterterm graphs (renormalised perturbation theory)
    S1=v('S',1); S1p=fd1(Sz(1,(),1)); F11=v('F1',1); F21=v('F2',1)
    d1=-F11; d2=S1p; dm=d2-S1
    S1K,S11=v('S',1,('K',)),v('S',1,('1',)); S1Kp,S11p=fd1(Sz(1,('K',),1)),fd1(Sz(1,('1',),0))
    S2=v('S',2); S2p=fd1(Sz(2,(),1))
    SS=S2+2*d1*S1-d2*S1K+dm*S11; SSp=S2p+2*d1*S1p-d2*S1Kp+dm*S11p
    D2=SSp; DM=D2-SS
    F12=v('F1',2); F11K,F111=v('F1',1,('K',)),v('F1',1,('1',))
    D1=-(F12+3*d1*F11-d2*F11K+dm*F111)
    F22=v('F2',2); F22K,F221=v('F2',2,('K',)),v('F2',2,('1',))
    f=lambda *i:v('F2',1,i); K,O,KK,KO,OO=f('K'),f('1'),f('K','K'),f('K','1'),f('1','1')
    def A(d1,d2,dm,D1,D2,DM,half=1.):
        return 5*d1*F22-d2*F22K+dm*F221+3*d1**2*F21+3*d1*(-d2*K+dm*O)+half*(d2**2*KK-d2*dm*KO+dm**2*OO)+3*D1*F21-D2*K+DM*O
    CT=A(d1,d2,dm,D1,D2,DM); a2A=F22+3*d1*F21-d2*K+dm*O
    # ---------- side B: Z2*Gamma_bare(m0) from functions of the internal mass M=1+h only
    hs=np.arange(-4,5)*.02
    cf=lambda wh,L: np.polyfit(hs,[v(wh,L,(),1+h) for h in hs],8)[::-1]
    c={(w,L):cf(w,L) for w in ('S','F1','F2') for L in (1,2)}
    N=4
    mul=lambda a,b: np.convolve(a,b)[:N]
    def ofh(co,h):
        r=np.zeros(N); pw=np.array([1.]+[0]*(N-1))
        for ck in co: r=r+ck*pw; pw=mul(pw,h)
        return r
    X=lambda r,L: np.concatenate([np.zeros(L),r])[:N]
    h=np.zeros(N)
    for _ in range(5): h=-(X(ofh(c['S',1],h),1)+X(ofh(c['S',2],h),2))     # M0=1-Sigma(1;M0), needed to x^2
    h[3]=0
    den=np.array([1.,0,0,0])+X(ofh(c['F1',1],h),1)+X(ofh(c['F1',2],h),2)
    Z=np.array([1.,0,0,0]); 
    for _ in range(4): Z=np.array([1.,0,0,0])-mul(den-np.array([1.,0,0,0]),Z)
    F2=X(ofh(c['F2',1],h),1)+X(ofh(c['F2',2],h),2)
    a=mul(Z,F2)     # x^3 coefficient without the bare three-loop F23 = a3-F23
    # controls (term formula of TOT-M with one error each)
    h1,h2=h[1],h[2]; dF21,hF21=c['F2',1][1],c['F2',1][2]; dF22=c['F2',2][1]; z1,z2=Z[1],Z[2]
    T=lambda z1,z2,h1,h2,k=1.,cr=1.: z1*F22+h1*dF22+cr*z1*h1*dF21+h2*dF21+k*h1**2*hF21+z2*F21
    r=dict(d1=d1,d2=d2,dm=dm,D1=D1,D2=D2,DM=DM,F22=F22,h1=h1,h2=h2,z1=z1,z2=z2,a2A=a2A,a2B=a[2],ctA=CT/64,ctB=a[3]/64)
    r['TOT-M terms']=T(z1,z2,h1,h2)/64
    r['Lean ctW']=(d2*F22+(dm-d2)*c['F2',2][1]+(dm-d2)**2*hF21+D2*F21+(DM-D2)*dF21)/64
    r['ctl factor 1/2 dropped']=T(z1,z2,h1,h2,2.)/64
    r['ctl dm2 at unshifted mass']=T(z1,z2,h1,-c['S',2][0])/64
    r['ctl z1*h1 cross term dropped']=T(z1,z2,h1,h2,1.,0.)/64
    r['ctl Z1=1, Z2 kept (graphs)']=A(0,d2,dm,0,D2,DM)/64
    r['ctl vertex ct kept, Z2 line ct dropped']=A(d1,0,dm-d2,D1,0,DM-D2)/64
    r['ctl 2-loop mass ct without insertions']=A(d1,d2,dm,D1,D2,D2-S2)/64
    r['ctl 2-loop: a2 without Z1']=F22-d2*K+dm*O
    if verbose:
        for k_,x in r.items(): print('%-42s %.12f'%(k_,x))
        print('rel diff ct A-B %.1e  a2 A-B %.1e  Z1-Z2: one loop %.1e two loop %.1e'%(CT/a[3]-1,a2A/a[2]-1,d1/d2-1,D1/D2-1),flush=True)
    return r
if __name__=='__main__':
    for l,L in [tuple(map(float,a.split(","))) for a in sys.argv[1:]] or ((11/13,40/13),):
        for n in ((32,) if l>.5 else (32,)):
            t=time.time(); print('\n== lambda=%.6f Lambda=%.6f n=%d'%(l,L,n)); run(l,L,n); print('time',round(time.time()-t))
