"""O4, letter C: the coefficient c(hard variables) of the soft label in f3i and f3j against k * F2 numerator of the hard two-loop graph (f2a, f2b), modulo total derivatives
sum_e d/dalpha_e [alpha_e u w q_e * density] in the electron parameters at fixed photon parameters.  Step 1: linear algebra modulo a prime at one d, for the supports."""
from exact import *
from flint import nmod_mat,nmod
import random
def setup(f):
    if f=='i': L,e,N=fam('i',(1,1,1,3,2,2,2,0,0)); hard=[(1,y,{0:-y},w),(2,q,{0:-q,1:-r},u)]; base,nu=['x','3','y','4','x','5','y'],(1,1,2,2,2); es={4:2,5:2,6:2}
    else: L,e,N=fam('j',(1,1,1,3,3,2,0,0,0)); hard=[(1,y,{0:-y},w),(2,x,{0:-x,1:-x},u)]; base,nu=['x','3','y','4','y','3','x'],(1,1,3,2,0); es={4:3,5:2}
    K=chain([0],hard); k=K(N); c=prop(part(k,SW,1),part(K(ld(L,e,UN(3))),SW,1)); F=K(two(base,'p',(1,2),nu)).compose(O,O,O,O,O,q,y,x,r,w,u,d,ctx=B)
    return c,F,es
def ops(f):
    """T_e(Q)/1 for Q = u w Qh, as polynomial operators"""
    qq,rr=(q,r) if f=='i' else (x,x); h=Q(1,2)
    al={4:h*(y*u-rr*(1-qq)*w),5:h*rr*w,6:h*(qq-rr)*w}      # alpha_e * u w
    dV={4:0,5:1,6:1}; dr={4:O,5:(1-rr),6:-rr}; dq={4:O,5:(1-qq),6:(1-qq)}; dW={4:I,5:(1-rr)**2,6:rr**2}; ds={4:I,5:(1-qq)*(1-rr),6:-rr*(1-qq)}
    def T(e,nu,P,K=0):     # P polynomial Qh; Q=uwP; result polynomial
        a_=al[e]; Pu=P.derivative(10); Pw=P.derivative(9); Py=P.derivative(6)
        dP=O
        if f=='i': dP+=2*u*(dq[e]*P.derivative(5)+dr[e]*P.derivative(8))
        else: dP+=2*u*dr[e]*P.derivative(7)
        dP+=-2*u*u*dV[e]*Pu-2*w*w*dW[e]*Pw+2*w*(ds[e]-y*dW[e])*Py
        lnuw=-2*u*dV[e]-2*w*dW[e]
        shift=K*(2*u*dV[e]+2*w*dW[e])      # P stands for P/(uw)^K
        E=dV[e]*(2*qq-qq**2)+2*y*ds[e]-y**2*dW[e]
        if e!=4: lnuw=-2*u*dV[e]; a_=h*(rr if e==5 else qq-rr); pf=u      # Q = u P is enough for the lines 5, 6
        else: pf=u*w
        return nu*pf*P+a_*(dP+(lnuw+shift)*P-d*(u*dV[e]+w*dW[e])*P-E*P)
    return T
def modvec(P,p,dv,idx):
    o={}
    for e,c in P.to_dict().items():
        e=tuple(map(int,e)); k=e[5:11]; o[k]=(o.get(k,0)+int(c.p)*pow(int(c.q),-1,p)*pow(dv,e[11],p))%p
    return o
if __name__=='__main__':
    f=sys.argv[1]; dg=int(sys.argv[2]); uwmax=int(sys.argv[3]); KK=int(sys.argv[4]); c,F,es=setup(f); T=ops(f); c*=(u*w)**KK; F*=(u*w)**KK; print(f,'terms c',len(c),'F2',len(F),'max (u,w) degree',max(wt(c,(0,)*9+(1,1,0))),max(wt(F,(0,)*9+(1,1,0))),flush=True)
    p=2**31-1; dv=random.Random(1).randrange(p); un=[]
    vs=(y,q,r) if f=='i' else (y,x)
    mons=[(m,i,j) for m in itertools.product(range(dg+1),repeat=len(vs)) if sum(m)<=dg for i in range(uwmax+2*KK) for j in range(uwmax+2*KK) if i+j<=uwmax-2+2*KK and i<=KK+uwmax-2 and j<=KK+uwmax-2]
    cols=[]
    for e,nu in es.items():
        for m,i,j in mons:
            P=u**i*w**j
            for v,k in zip(vs,m): P*=v**k
            un.append((e,m,i,j)); cols.append(modvec(T(e,nu,P,KK),p,dv,None))
    cv=modvec(c,p,dv,None); Fv=modvec(F,p,dv,None); keys={k:i for i,k in enumerate(sorted(set(cv)|set(Fv)|{k for z in cols for k in z}))}
    print('unknowns',len(un),'equations',len(keys),flush=True)
    M=nmod_mat(len(keys),len(un)+2,p)
    for j,z in enumerate(cols+[Fv,cv]):
        for k,v in z.items(): M[keys[k],j]=v
    R,rk=M.rref(); n=len(un); piv=[]; i=0
    for i in range(rk):
        piv.append(next(j for j in range(n+2) if int(R[i,j])!=0))
    print('rank',rk,'c in the span of F2 and total derivatives:',n+1 not in piv,'; F2 itself not in it:',n in piv)
    if n+1 not in piv:
        z=int(R[piv.index(n),n+1]) if n in piv else None; print('coefficient of F2:',z if z is None or z<p//2 else z-p,' nonzero unknowns',sum(1 for i,j in enumerate(piv) if j<n and int(R[i,n+1])!=0))
