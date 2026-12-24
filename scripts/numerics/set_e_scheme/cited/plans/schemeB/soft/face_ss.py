"""Two-soft faces: soft loops s1, s2 (photon momenta k1, k2), at most one hard loop h with Laplace mass M (pointwise),
hard loop reduced by core.One. Soft structures kept raw: (omega, a1, a2, c1, c2, c12) = kap1^a1 kap2^a2 D1^c1 D2^c2 D12^c12,
photons 1/kap1 1/kap2 implicit; D_S = (p-K_S)^2-1. Transverse average over l_perp (single hard loop)."""
from core import *
from lower import Graph
from flint import nmod_mpoly_ctx
from math import factorial
VN=['k1','k2','D1','D2','D12','t1','t2','L','E']; WT=(2,2,1,1,1,1,1,0,0)
X=nmod_mpoly_ctx.get(VN,modulus=P); k1,k2,D1,D2,D12,t1,t2,Lv,Ev=X.gens(); one=X.from_dict({(0,)*9:1}); H=H2
wt=lambda e:sum(a*b for a,b in zip(e,WT))
def tr_(p,W): return X.from_dict({e:c for e,c in p.to_dict().items() if wt(e)<=W})
def lavg(a,b,n):
    """<t1^a t2^b> over l_perp directions: (coef, l2 pow, k1p2 pow, k2p2 pow, k12p pow)"""
    if (a+b)%2: return []
    den=1
    for i in range((a+b)//2): den=den*iv(n+2*i)%P
    out=[]
    for m in range(min(a,b)+1):
        if (a-m)%2 or (b-m)%2: continue
        out.append((comb(a,m)*comb(b,m)*factorial(m)*dfact(a-m-1)*dfact(b-m-1)%P*den%P,(a+b)//2,(a-m)//2,(b-m)//2,m))
    return out
class FaceSS:
    def __init__(s,d,M): s.d=d; s.M=M%P; s.I=One(M,d)
    def graph(s,seg,vert,roles,kind='p',mupos=None):
        nl=max(v for v in vert if v!='I')+1; g=Graph(nl,seg,vert); N=g.run(kind,mupos); d=s.d; M=s.M
        k1p=(k1-D1)*H; k2p=(k2-D2)*H; k12=(D12-D1-D2)*H+0*one   # (k1+k2)^2-2(k1+k2)p = k1+k2+2k12 - ... -> k1.k2
        k12=(D12-D1-D2-k1-k2)*H+(k1+k2)*H  # placeholder fixed below
        # (p-k1-k2)^2-1 = kap1+kap2+2k1.k2 -2k1p-2k2p  => k1.k2 = (D12 - kap1 - kap2 + 2k1p + 2k2p)/2 = (D12 - D1 - D2)/2
        k12=(D12-D1-D2)*H
        lp=(Lv-Ev)*H; ts={'s1':t1,'s2':t2}; kp={'s1':k1p,'s2':k2p}
        sub={}
        for i in range(nl):
            for j in range(i,nl):
                ri,rj=roles.get(i),roles.get(j)
                if ri is None or rj is None: v=0*one
                elif ri==rj: v={'s1':k1,'s2':k2,'h':Lv}[ri]
                elif {ri,rj}=={'s1','s2'}: v=k12
                else:
                    sr=ri if ri!='h' else rj; v=ts[sr]+kp[sr]*lp
                sub['s%d%d'%(i,j)]=v
            r=roles.get(i); sub['s%dp'%i]=0*one if r is None else (lp if r=='h' else kp[r])
        names=g.R.names(); Y=nmod_mpoly_ctx.get(names[1:],modulus=P); subs=[sub[n] for n in names[1:]]
        res=defaultdict(lambda:defaultdict(int)); n_=(d-1)%P; hard='h' in roles.values()
        Dsoft={('s1',):D1,('s2',):D2,('s1','s2'):D12}
        l2p=Lv-lp**2; k1T=k1-k1p**2; k2T=k2-k2p**2; k12T=k12-k1p*k2p
        for key,pol in N.items():
            cnt=defaultdict(int)
            for q in key: cnt[tuple(sorted(roles[i] for i in q))]+=1
            nsoft=sum(m for lab,m in cnt.items() if 'h' not in lab); W=nsoft-4
            if W<0: continue
            dd={}
            for e,c in pol.to_dict().items():
                v=int(c.p)*iv(int(c.q))%P*pow(d,int(e[0]),P)%P; kk=tuple(int(x) for x in e[1:]); dd[kk]=(dd.get(kk,0)+v)%P
            num=tr_(Y.from_dict({kk:v for kk,v in dd.items() if v}).compose(*subs),W)
            offE=0; offD={('s1',):0,('s2',):0,('s1','s2'):0}
            for lab,m in cnt.items():
                if 'h' not in lab: offD[lab]+=m; continue
                sl=tuple(x for x in lab if x!='h')
                if not sl: offE+=m; continue
                dl=Dsoft[sl]+2*sum((ts[x]+kp[x]*lp for x in sl),0*one)
                ser=0*one; pw=one
                for j in range(W+1): ser+=binom(-m,j)*pw*Ev**(W-j); pw=tr_(pw*dl,W)
                num=tr_(num*tr_(ser,W),W); offE+=m+W
            for e,c in num.to_dict().items():
                a1,a2,c1,c2,c12,x1,x2,eL,eE=e
                om=4+2*a1+2*a2+(c1-offD[('s1',)])+(c2-offD[('s2',)])+(c12-offD[('s1','s2')])+x1+x2
                if om>0: continue
                for w,pl,q1,q2,qm in lavg(x1,x2,n_):
                    sp_=k1T**q1*k2T**q2*k12T**qm; hp=(l2p**pl)*Lv**eL*Ev**eE
                    for es,cs in sp_.to_dict().items():
                        sk=(om,es[0]+a1,es[1]+a2,es[2]+c1-offD[('s1',)],es[3]+c2-offD[('s2',)],es[4]+c12-offD[('s1','s2')])
                        for eh,chh in hp.to_dict().items():
                            if hard:
                                r=s.I.J(eh[7],offE-eh[8]); vec={i:x for i,x in enumerate(r) if x}
                            else:
                                assert eh[7]==0 and eh[8]==0; vec={'1':1}
                            for i,x in vec.items(): res[sk][i]=(res[sk][i]+c*w%P*cs%P*chh%P*x)%P
        return res
    def sig(s):
        d=s.d; r=[0,0,0]
        for (a,n),c in {(0,1):2,(1,1):(d-2)*H%P,(0,0):(P-(d-2)*H)%P}.items():
            for i,x in enumerate(s.I.J(a,n)): r[i]=(r[i]-c*x)%P
        return r   # = -Sigma_os  (the coefficient c of the unit insertion)
