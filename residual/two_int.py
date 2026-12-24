from two_k import *
from math import gamma as G_
nl=2
def prep_(x,fo):
    out=[]
    for T in fo:
        by={}
        for e,c in T.N.items():
            q=sum(e[1:])+sum(x.nu)-nl*(2+x.mm); by.setdefault(q,{}); by[q][e]=c
        out.append({q:x.R.from_dict(v) for q,v in by.items() if any(v.values())})
    return out
def integrand(x,fo,pp,al):
    s=0;h0=0
    pre=1.0/x.g
    for i in x.L: pre=pre*al[i]**(x.nu[i]-1)
    for T,by in zip(fo,pp):
        U=num(T.U,al); 
        if T.blocks is None: Phi=num(x.F,al)/U
        else: Phi=sum(num(UFblock(x,B)[1],al)/num(UFblock(x,B)[0],al) for B in T.blocks)
        dm=1.0
        if T.soft is not None:
            B=T.blocks[T.soft]; g=[i for i in B if i<2][0]; dm=(al[g]/num(UFblock(x,B)[0],al))**T.k
        w=T.sign*pre*dm*U**(-2.0-x.mm)
        for q,P in by.items():
            v=num(P,al)
            if q<0: raise Exception((q,))
            if q==0: s=s-w*v*np.log(Phi); h0=h0+w*v
            else: s=s+w*v*G_(q)*Phi**(-q)
    return s,h0
def de(n,L=3.0):
    u=np.linspace(-L,L,n); h=u[1]-u[0]; s=np.pi/2*np.sinh(u); x0=1/(1+np.exp(-2*s)); x1=1/(1+np.exp(2*s)); w=h*np.pi/2*np.cosh(u)*2*x0*x1; return x0,x1,w
if __name__=='__main__':
    for n in (41,61,81):
        X,Xc,wX=de(n,2.9)
        x,y,r=np.meshgrid(range(n),range(n),range(n),indexing='ij')
        # f2b: block A=(1,3) scale r, block S=(0,2) scale 1-r (projective)
        al=[Xc[r]*Xc[y],X[r]*Xc[x],Xc[r]*X[y],X[r]*X[x],None]; J=X[r]*Xc[r]*wX[x]*wX[y]*wX[r]
        with np.errstate(all='ignore'): v,h=integrand(b,fb,prep_(b,fb),al)
        v=np.nan_to_num(v); print('f2b sub',n,(v*J).sum(),'h0 max',np.nanmax(abs(h*J)))
