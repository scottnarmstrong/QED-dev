"""Leading one-soft face (all orders omega<=0) of an F2-projected graph, hard photons with Laplace masses (pointwise in their
parameters), hard loops reduced to one-loop on-shell masters, soft structures kept as (omega,a,n): int (k^2)^(a-1) D^(-n)."""
from core import *
from lower import Graph
from flint import nmod_mpoly_ctx
from math import factorial
VN=['kap','D','t1','t2','t12','L1','E1','L2','E2']; WT=(2,1,1,1,0,0,0,0,0)
X=nmod_mpoly_ctx.get(VN,modulus=P); kap,Dv,t1,t2,t12,L1,E1,L2,E2=X.gens(); one=X.from_dict({(0,)*9:1})
wt=lambda e:sum(a*b for a,b in zip(e,WT))
def trunc(p,W): return X.from_dict({e:c for e,c in p.to_dict().items() if wt(e)<=W})
def tmul(a,b,W): return trunc(a*b,W)
H=iv(2)
def poch(x,k):   # Gamma(x+k)/Gamma(x) mod P, integer k
    r=1
    if k>=0:
        for i in range(k): r=r*(x+i)%P
    else:
        for i in range(1,-k+1): r=r*iv(x-i)%P
    return r
def rho(a,n,d):  # G(a,n)/G(0,2), G(a,n)=int (k^2)^(a-1) ((k-p)^2-1)^(-n), massless DR
    if n<=0: return 0
    h=d*H%P; s=(-1)**(a+n)
    r=poch((3-h)%P,(1-a+n)-3)*poch((d-4)%P,(2*a-n+2))%P*poch((d-3)%P,(a-n+2))%P
    # 1/Gamma(n) relative to 1/Gamma(2)
    g=1
    for i in range(1,n): g=g*i
    return s*r*iv(g)%P
def avg(a,b,c,n):
    """<t1^a t2^b t12^c> over independent transverse rotations: list of (coef, kp2 power, l1p2 power, l2p2 power)"""
    out=[]
    if (a+c)%2: return out
    den=1
    for i in range((a+c)//2): den=den*iv(n+2*i)%P
    for m in range(min(a,c)+1):
        if (a-m)%2 or (c-m)%2 or (m+b)%2: continue
        w=comb(a,m)*comb(c,m)*factorial(m)*dfact(a-m-1)*dfact(c-m-1)%P*den%P
        q=(m+b)//2; d2=1
        for i in range(q): d2=d2*iv(n+2*i)%P
        w=w*dfact(m+b-1)%P*d2%P
        out.append((w,(a-m)//2+q,(a+c)//2,(c-m)//2+q))
    return out
class Face:
    def __init__(s,d,masses):
        s.d=d; s.ones={M:One(M,d) for M in set(masses.values())}; s.masses=masses
    def graph(s,seg,vert,roles,kind='p'):
        """roles: {loop: 's'|'h1'|'h2'}; masses {'h1':M2,...}. Returns {(omega,a,n): {((M,i),...): c}}"""
        nl=max(v for v in vert if v!='I')+1; g=Graph(nl,seg,vert); N=g.run(kind); d=s.d
        sl=[l for l,r in roles.items() if r=='s'][0]; hs={r:l for l,r in roles.items() if r!='s'}
        hv={'h1':(L1,E1,t1),'h2':(L2,E2,t2)}
        ssp=(kap-Dv)*H
        sub={}
        for i in range(nl):
            for j in range(i,nl):
                ri,rj=roles.get(i),roles.get(j)
                if ri is None or rj is None: v=0*one
                elif ri=='s' and rj=='s': v=kap
                elif ri=='s' or rj=='s':
                    h=rj if ri=='s' else ri; L,E,t=hv[h]; v=t+ssp*(L-E)*H
                elif ri==rj: v=hv[ri][0]
                else: v=t12+(L1-E1)*H*(L2-E2)*H
                sub['s%d%d'%(i,j)]=v
            r=roles.get(i)
            sub['s%dp'%i]=0*one if r is None else (ssp if r=='s' else (hv[r][0]-hv[r][1])*H)
        names=g.R.names(); Y=nmod_mpoly_ctx.get(names[1:],modulus=P); subs=[sub[n] for n in names[1:]]
        res=defaultdict(lambda:defaultdict(int)); n_=(d-1)%P
        Ls={'h1':L1,'h2':L2}; Es={'h1':E1,'h2':E2}
        for key,pol in N.items():
            nD=sum(1 for q in key if q==(sl,)); W=nD-2
            if W<0: continue
            nh={'h1':0,'h2':0}; mh={'h1':0,'h2':0}
            for q in key:
                if q==(sl,): continue
                hh=[roles[i] for i in q if roles[i]!='s']; assert len(hh)==1,(key,q)
                if sl in q: assert len(q)==2; mh[hh[0]]+=1
                else: assert len(q)==1; nh[hh[0]]+=1
            dd={}
            for e,c in pol.to_dict().items():
                v=int(c.p)*iv(int(c.q))%P*pow(d,int(e[0]),P)%P
                dd[tuple(int(x) for x in e[1:])]=(dd.get(tuple(int(x) for x in e[1:]),0)+v)%P
            num=trunc(Y.from_dict({k:v for k,v in dd.items() if v}).compose(*subs),W)
            off={}
            for h in ('h1','h2'):
                m=mh[h]
                if not m: off[h]=nh[h]; continue
                L,E,t=hv[h]; dl=Dv+2*t+(kap-Dv)*(L-E)*H; ser=0*one; pw=one
                for j in range(W+1):
                    ser+=binom(-m,j)*pw*Es[h]**(W-j); pw=tmul(pw,dl,W)
                num=tmul(num,trunc(ser,W),W); off[h]=nh[h]+m+W
            for e,c in num.to_dict().items():
                a,b,x1,x2,x12,l1,e1,l2,e2=e; om=2+2*a+(b-nD)+x1+x2
                if om>0: continue
                for w,pk,p1,p2 in avg(x1,x2,x12,n_):
                    # kp2^pk -> (kap-(kap-D)^2/4)^pk ; lp2 -> L-(L-E)^2/4
                    kp=(kap-(kap-Dv)**2*iv(4))**pk
                    hp=one
                    for h,pp in (('h1',p1),('h2',p2)):
                        if pp: hp*= (Ls[h]-(Ls[h]-Es[h])**2*iv(4))**pp
                    hp=hp*L1**l1*L2**l2*E1**e1*E2**e2
                    for ek,ck in kp.to_dict().items():
                        A_,B_=ek[0]+a,ek[1]+b-nD
                        for eh,chh in hp.to_dict().items():
                            vec={():c*w%P*ck%P*chh%P}
                            for h,iL,iE in (('h1',5,6),('h2',7,8)):
                                if h not in hs: assert eh[iL]==0 and eh[iE]==0; continue
                                M=s.masses[h]
                                if getattr(s,'raw',False):
                                    vec={k+((M,(eh[iL],off[h]-eh[iE])),):v for k,v in vec.items()}; continue
                                r=s.ones[M].J(eh[iL],off[h]-eh[iE])
                                vec={k+((M,i),):v*x%P for k,v in vec.items() for i,x in enumerate(r) if x}
                            for k,v in vec.items():
                                kk=tuple(sorted(k)); res[(om,A_,-B_)][kk]=(res[(om,A_,-B_)][kk]+v)%P
        return res
    def sigma1(s,M):
        """on-shell Sigma_conv(1) of a one-loop self-energy with photon mass^2 M, as master vector"""
        d=s.d; I=s.ones[M]; r=[0,0,0]
        for (a,n),c in {(0,1):2,(1,1):(d-2)*H%P,(0,0):(P-(d-2)*H)%P}.items():
            for i,x in enumerate(I.J(a,n)): r[i]=(r[i]+c*x)%P
        return {((M,i),):x for i,x in enumerate(r) if x}
def vmul(a,b):
    r=defaultdict(int)
    for k,v in a.items():
        for l,w in b.items(): r[tuple(sorted(k+l))]=(r[tuple(sorted(k+l))]+v*w)%P
    return dict(r)
def vadd(acc,f,c=1):
    for k,v in f.items():
        for l,w in v.items(): acc[k][l]=(acc[k][l]+c*w)%P
def scale(f,vec):
    return {k:vmul(v,vec) for k,v in f.items()}
