"""Exact merged lifted densities, leading coefficients along u, one-loop atoms in both schemes."""
import sympy as sp, itertools, json
from sympy import QQ
from sympy.polys.rings import ring
from tr import geom, tgt
from low import d as dS
def merged(nm,name,scal):
    T={}
    for l,c in tgt(name):
        f=sum(v*dS**i for i,v in enumerate(c)); T[tuple(l)]=T.get(tuple(l),0)+f
    for l,f in scal.items(): T[l]=T.get(l,0)+f
    return {l:sp.expand(f) for l,f in T.items() if sp.expand(f)!=0}
class Den:
    def __init__(s,nm,T,fac=1):
        """density prod alpha^(nu-1)/Gamma(nu) * U^(-d/2-mm) * Num * exp(-F/U) on the lines with nu>0"""
        V,m2,z,nl=geom(nm); s.V,s.m2,s.nl=V,m2,nl; NV=len(V)
        nu=[max(0,max(l[i] for l in T)) for i in range(NV)]; s.nu=nu; s.L=[i for i in range(NV) if nu[i]]
        R,*g=ring(['d']+[f'a{i}' for i in range(NV)],QQ); s.R=R; D,al=g[0],g[1:]
        A=[[sum((al[i]*V[i][p]*V[i][q] for i in range(NV)),R(0)) for q in range(nl)] for p in range(nl)]
        b=[sum((al[i]*V[i][p]*V[i][nl] for i in range(NV)),R(0)) for p in range(nl)]
        c=sum((al[i]*(m2[i]-V[i][nl]**2) for i in range(NV)),R(0))
        if nl==1: U=A[0][0]; F=c*U+b[0]**2
        else: U=A[0][0]*A[1][1]-A[0][1]**2; F=c*U+(A[1][1]*b[0]**2-2*A[0][1]*b[0]*b[1]+A[0][0]*b[1]**2)
        # exponent: sum alpha(D) minimised over k with p^2=-1:  c + b A^-1 b  (since (v.p)^2 -> -1)
        s.U,s.F=U,F; dU=[U.diff(x) for x in al]; dF=[F.diff(x) for x in al]; memo={}
        def der(k):
            k=tuple(k)
            if k in memo: return memo[k]
            if not any(k): r=(R(1),0)
            else:
                i=next(i for i in range(NV) if k[i]); q=list(k); q[i]-=1; Pn,m=der(q)
                r=(-Pn.diff(al[i])*U**2+(D/2+m)*Pn*dU[i]*U+Pn*(dF[i]*U-F*dU[i]),m+2)
                P2,m2_=r
                while m2_>0:
                    qq,rem=divmod(P2,U)
                    if rem: break
                    P2=qq; m2_-=1
                r=(P2,m2_)
            memo[k]=r; return r
        parts=[]
        for l,f in T.items():
            Pn,m=der([nu[i]-l[i] for i in range(NV)]); cf=R(0)
            pf=sp.Poly(f*fac,dS)
            for (e,),co in pf.terms(): cf+=D**e*QQ(co.p,co.q)
            parts.append((Pn*cf*(-1)**(sum(l)%2),m))
        mm=max(m for _,m in parts); N=sum((Pn*U**(mm-m) for Pn,m in parts),R(0))
        kill=lambda P:R.from_dict({e:c for e,c in P.items() if all(e[1+i]==0 for i in range(NV) if i not in s.L)})
        N=kill(N);s.U=kill(U);s.F=kill(F)
        while mm>0:
            qq,rem=divmod(N,s.U)
            if rem: break
            N=qq;mm-=1
        s.N,s.mm=N,mm; g_=1
        for i in s.L: g_*=sp.factorial(nu[i]-1)
        s.g=int(g_)
def lead(P,us):
    """iterated leading part: us list of weight dicts line->w, first applied first (dominant)"""
    for u in us:
        o=min(sum(u.get(i,0)*e[1+i] for i in range(len(e)-1)) for e in P); P=P.ring.from_dict({e:c for e,c in P.items() if sum(u.get(i,0)*e[1+i] for i in range(len(e)-1))==o})
    return P
d=dS
SC1p={(1,0):4*d*(d-2)**2}; SC1t={(1,0):-4*(d-2)}
SC2b={(-1,1,3,0,0):-8*d*(d-2)**3,(0,1,2,0,0):12*d*(d-2)**3,(0,1,3,0,0):32*(d-2)**2*(2*d-3),(1,1,2,0,0):32*(d-2)**2}
if __name__=='__main__':
    for nm,name,sc in (('1a','F1aV0p',SC1p),('1a','F1aV0t',SC1t),('1a','F1aV1p',{}),('2b','F2bV0p',SC2b)):
        x=Den(nm,merged(nm,name,sc)); print(name,'nu',x.nu,'mm',x.mm,'terms',len(x.N),'U',x.U,'F',x.F, x.N.as_expr().factor() if nm=='1a' else '')
