"""j2(4,lam,Lam) in the model from bare pieces at finite regulators; limit to be compared with the DR value 45.0012141. usage: lam Lam n"""
from model_point import *
import mpmath as mp
def sharpV2(g,l2,L2,n):    # zero-momentum massless vertex constant: overall UV leading part of the F1 density, exp(-sum (1+lam^2) a)
    D=dict(den(g,'t0')); lo=min(sum(e) for e in D['N']); D['N']={e:c for e,c in D['N'].items() if sum(e)==lo}
    X,Xc,w=de(n,3.2); i,j,m=np.meshgrid(range(n),range(n),range(n),indexing='ij')
    def f(al,J):
        U=ev(D['U'],al); base=U**(-2-D['mm'])/D['g']*ev(D['N'],al)
        for i_,x in enumerate(al):
            if D['nu'][i_]>1: base=base*x**(D['nu'][i_]-1)
        q=lo-2*(2+D['mm'])+sum(D['nu']); assert q==0,q; w_=0.
        for a,s in ((1+l2,1),(1+L2,-1)):
            for b,t in ((1+l2,1),(1+L2,-1)): w_=w_-s*t*np.log(a*al[0]+b*al[1])
        return float(np.nansum(base*w_*J))
    with np.errstate(all='ignore'):
        if g=='2b': return f([Xc[m]*Xc[i],X[m]*Xc[j],Xc[m]*X[i],X[m]*X[j]],w[i]*w[j]*w[m]*X[m]*Xc[m])/8
        return sum(f([Xc[k]*Xc[m]*Xc[i],Xc[k]*X[m]*Xc[j],Xc[k]*Xc[m]*X[i],np.full(i.shape,X[k]),Xc[k]*X[m]*X[j]],w[i]*w[j]*w[m]*w[k]*Xc[k]**3*X[m]*Xc[m]) for k in range(n))/8
def label(nu,l2,L2,n):
    D0=den('2a','t0'); D=dict(U=D0['U'],F=D0['F'],mm=0,g=math.prod(math.factorial(v-1) for v in nu if v),nu=nu)
    X,Xc,w=de(n,3.0); i,j,m=np.meshgrid(range(n),range(n),range(n),indexing='ij'); tot=0.
    def g(al,J):
        U=ev(D['U'],al); Phi=ev(D['F'],al)/U; b=U**-2./D['g']*J; q=sum(nu)-4; v=0.
        for i_,x in enumerate(al):
            if nu[i_]>1: b=b*x**(nu[i_]-1)
        for a,s in ((l2,1),(L2,-1)):
            for c,t in ((l2,1),(L2,-1)): v=v+s*t*math.gamma(q)*(Phi+a*al[0]+c*al[1])**(-q)
        return float(np.nansum(b*v))
    with np.errstate(all='ignore'):
        if nu[4]==0: return g([Xc[m]*Xc[i],X[m]*Xc[j],Xc[m]*X[i],X[m]*X[j],np.zeros(i.shape)],w[i]*w[j]*w[m]*X[m]*Xc[m])
        return sum(g([Xc[k]*Xc[m]*Xc[i],Xc[k]*X[m]*Xc[j],Xc[k]*Xc[m]*X[i],np.full(i.shape,X[k]),Xc[k]*X[m]*X[j]],w[i]*w[j]*w[m]*w[k]*Xc[k]**3*X[m]*Xc[m]) for k in range(n))
def job(a):
    kind,arg,l2,L2,n=a
    if kind=='slab': return slab('t0',l2,L2,n,arg)
    if kind=='V': return sharpV2(arg,l2,L2,min(n,45) if arg=='2a' else n)
    if kind=='L': return label(arg,l2,L2,n)
if __name__=='__main__':
    import multiprocessing as M
    lam,Lam,n=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); l2,L2=lam**2,Lam**2
    LN=[(1,1,2,2,0),(1,1,3,1,0),(1,1,1,2,1),(1,1,1,1,2)]
    jobs=[('V','2a',l2,L2,n),('V','2b',l2,L2,81)]+[('L',v,l2,L2,121 if v[4]==0 else n) for v in LN]+[('slab',m,l2,L2,n) for m in range(n)]
    with M.Pool(14) as p: r=p.map(job,jobs,chunksize=1)
    V2=r[0]+r[1]; J22,J31,J121,J112=r[2:6]; F12=(sum(r[6:])+twob('t0',l2,L2,121))/8
    mp.mp.dps=20; p=lambda x:x*x+l2*(1-x); P=lambda x:x*x+L2*(1-x); I=lambda f:float(mp.quad(f,[0,lam**2,lam,10*lam if 10*lam<.9 else .9,1]))
    J12=I(lambda x:x*(1/p(x)-1/P(x))); J13=I(lambda x:x*x*(1/p(x)**2-1/P(x)**2)/2); J11=I(lambda x:mp.log(P(x)/p(x))); Bp=-I(lambda x:x*(1-x)*(1/p(x)-1/P(x)))
    F11=one('t0',l2,L2,401)/8; dF11=one('t1',l2,L2,401)/8; m1=one('S0',l2,L2,401)/2; V1=math.log((1+L2)/(1+l2)); S1=-4*J12
    K12=F12-m1*dF11-V2-V1*F11+V1**2; L=16*(J22+J121+2*J112)+32*(J31-J13*J11); TCL=48*J12**2+32*J12*Bp; S2=L+S1**2-TCL; j1=F11-V1-S1
    print('lam',lam,'Lam',Lam,'n',n,'F12',F12,'V2',V2,'S1',S1,'S2',S2,'j1',j1,'j2',K12-S1*j1-S2,' [with S2=L only:',K12-S1*j1-L,']',flush=True)
