"""Leading one-soft face with a coupled two-loop hard part (or fewer hard loops); hard integrals as indices of lap2's family
(a1,a2,b1,b2,b12); soft transverse average over k_perp. Soft structures (omega,a,n) as in face.py."""
from core import *
from lower import Graph
from face import poch,rho,trunc,tmul,H
from flint import nmod_mpoly_ctx
from math import factorial
VN=['kap','D','t1','t2','X1','X2','E1','E2','E12']; WT=(2,1,1,1,0,0,0,0,0)
X=nmod_mpoly_ctx.get(VN,modulus=P); kap,Dv,t1,t2,X1,X2,E1,E2,E12=X.gens(); one=X.from_dict({(0,)*9:1})
wt=lambda e:sum(a*b for a,b in zip(e,WT))
def tr_(p,W): return X.from_dict({e:c for e,c in p.to_dict().items() if wt(e)<=W})
def kavg(a,b,n):
    """<t1^a t2^b> over k_perp directions: list of (coef, kp2 pow, u2 pow, w2 pow, uw pow)"""
    if (a+b)%2: return []
    den=1
    for i in range((a+b)//2): den=den*iv(n+2*i)%P
    out=[]
    for m in range(min(a,b)+1):
        if (a-m)%2 or (b-m)%2: continue
        w=comb(a,m)*comb(b,m)*factorial(m)*dfact(a-m-1)*dfact(b-m-1)%P*den%P
        out.append((w,(a+b)//2,(a-m)//2,(b-m)//2,m))
    return out
class Face2:
    def __init__(s,d,M1,M2): s.d,s.M1,s.M2=d,M1%P,M2%P
    def subs(s,g,roles):
        M={'h1':s.M1,'h2':s.M2}; Xs={'h1':X1,'h2':X2}; Es={'h1':E1,'h2':E2}; ts={'h1':t1,'h2':t2}
        L2={h:Xs[h]+M[h] for h in M}; Lp={h:(L2[h]-Es[h])*H for h in M}; ssp=(kap-Dv)*H
        sub={}; nl=g.nl
        for i in range(nl):
            for j in range(i,nl):
                ri,rj=roles.get(i),roles.get(j)
                if ri is None or rj is None: v=0*one
                elif ri=='s' and rj=='s': v=kap
                elif ri=='s' or rj=='s':
                    h=rj if ri=='s' else ri; v=ts[h]+ssp*Lp[h]
                elif ri==rj: v=L2[ri]
                else: v=(E12-E1-E2)*H
                sub['s%d%d'%(i,j)]=v
            r=roles.get(i); sub['s%dp'%i]=0*one if r is None else (ssp if r=='s' else Lp[r])
        return sub,L2,Lp,ssp
    def graph(s,seg,vert,roles,kind='p',mupos=None):
        nl=max(v for v in vert if v!='I')+1; g=Graph(nl,seg,vert); N=g.run(kind,mupos); d=s.d
        sub,L2,Lp,ssp=s.subs(g,roles); names=g.R.names(); Y=nmod_mpoly_ctx.get(names[1:],modulus=P); subs=[sub[n] for n in names[1:]]
        rl=lambda q: tuple(sorted(roles[i] for i in q))
        soft='s' in roles.values(); hs=[r for r in ('h1','h2') if r in roles.values()]
        res=defaultdict(lambda:defaultdict(int)); n_=(d-1)%P
        u2=L2['h1']-Lp['h1']**2; w2=L2['h2']-Lp['h2']**2; uw=(E12-E1-E2)*H-Lp['h1']*Lp['h2']; kp2=kap-ssp**2
        Evar={('h1',):E1,('h2',):E2,('h1','h2'):E12}; Eidx={('h1',):6,('h2',):7,('h1','h2'):8}
        for key,pol in N.items():
            cnt=defaultdict(int)
            for q in key: cnt[rl(q)]+=1
            nD=cnt.pop(('s',),0); W=nD-2 if soft else 0
            if W<0: continue
            dd={}
            for e,c in pol.to_dict().items():
                v=int(c.p)*iv(int(c.q))%P*pow(d,int(e[0]),P)%P; k=tuple(int(x) for x in e[1:]); dd[k]=(dd.get(k,0)+v)%P
            num=tr_(Y.from_dict({k:v for k,v in dd.items() if v}).compose(*subs),W)
            off=defaultdict(int)
            for lab,m in cnt.items():
                if 's' in lab:
                    hl=tuple(x for x in lab if x!='s'); E_=Evar[hl]
                    dl=Dv+2*sum(({'h1':t1,'h2':t2}[h] for h in hl),0*one)+2*ssp*sum((Lp[h] for h in hl),0*one)
                    ser=0*one; pw=one
                    for j in range(W+1): ser+=binom(-m,j)*pw*E_**(W-j); pw=tmul_(pw,dl,W)
                    num=tr_(num*tr_(ser,W),W); off[hl]+=m+W
                else: off[lab]+=m
            for e,c in num.to_dict().items():
                a,b,x1,x2=e[:4]; om=2+2*a+(b-nD)+x1+x2 if soft else 0
                if om>0: continue
                rest=X.from_dict({(0,0,0,0)+tuple(e[4:]):1})
                for w,pk,pu,pw_,pm in (kavg(x1,x2,n_) if soft else [(1,0,0,0,0)]):
                    hp=rest*u2**pu*w2**pw_*uw**pm; kk=kp2**pk
                    for ek,ck in kk.to_dict().items():
                        A_,B_=ek[0]+a,ek[1]+b-nD
                        for eh,ch in hp.to_dict().items():
                            idx=(1-eh[4] if 'h1' in hs else -eh[4], 1-eh[5] if 'h2' in hs else -eh[5],
                                 off[('h1',)]-eh[6], off[('h2',)]-eh[7], off[('h1','h2')]-eh[8])
                            kk2=(om,A_,-B_) if soft else (0,0,0)
                            res[kk2][idx]=(res[kk2][idx]+c*w%P*ck%P*ch)%P
        return res
def tmul_(a,b,W): return tr_(a*b,W)
def sig_int(d,M,loop):
    """-Sigma_conv(1) of a one-loop SE with photon mass^2 M on loop 'h1'|'h2', as index dict"""
    h=H; v={(1,1):(2+(d-2)*h*M)%P,(0,1):(d-2)*h%P,(1,0):(P-(d-2)*h)%P}
    out={}
    for (a,b),c in v.items():
        idx=(a,0,b,0,0) if loop=='h1' else (0,a,0,b,0); out[idx]=(P-c)%P
    return out
def imul(A,B):
    r=defaultdict(int)
    for k,v in A.items():
        for l,w in B.items(): kk=tuple(x+y for x,y in zip(k,l)); r[kk]=(r[kk]+v*w)%P
    return dict(r)
def fadd(acc,f,c=1):
    for k,v in f.items():
        for l,w in v.items(): acc[k][l]=(acc[k][l]+c*w)%P
def fscale(f,B): return {k:imul(v,B) for k,v in f.items()}
