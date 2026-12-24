"""O4, letter C, third form. In the electron parameters themselves, at fixed (a1,a2,d) modulo a prime:
  pre (c + 4 F2) g = sum_e d/dalpha_e [alpha_e P_e/U^k g],  g=U^(-d/2)e^(-F/U), P_e polynomial. Boundary terms vanish (factor alpha_e; exponential)."""
from ccoef import *
from flint import nmod_mpoly_ctx
f=sys.argv[1]; dg=int(sys.argv[2]); k_=int(sys.argv[3]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 1
c,F,es=setup(f); p=2**31-1; rg=random.Random(seed); a1,a2,dv=[rg.randrange(1,p) for _ in range(3)]
S=nmod_mpoly_ctx.get(['a4','a5','a6'],p,Ordering.degrevlex); a4,a5,a6=S.gens(); Zr=S.constant(0); On=S.constant(1); i2=pow(2,-1,p)
if f=='j': a6=Zr
V=a2+a5+a6; U=(a1+a4+a5)*V-a5*a5; b1=a4+a5; b2=a5+a6; FF=V*b1*b1-2*a5*b1*b2+(a1+a4+a5)*b2*b2   # F = b^T adj(M) b
# chain variables: q=(a5+a6)/V, r=a5/V, u=1/(2V), w=V/(2U), y=(b1 V - a5 b2)/U
num={5:(b2,1,0),7:(b2,1,0),8:(a5,1,0),10:(S.constant(i2),1,0),9:(V*i2,0,1),6:(b1*V-a5*b2,0,1)}
def frac(P):
    T=[(tuple(map(int,e)),int(cc.p)*pow(int(cc.q),-1,p)%p) for e,cc in P.to_dict().items()]; g={}
    for e,cc in T: kk=e[:11]; g[kk]=(g.get(kk,0)+cc*pow(dv,e[11],p))%p
    vv=max(e[5]+e[7]+e[8]+e[10] for e in g); uu=max(e[6]+e[9] for e in g); pw={}
    def pwr(i,n):
        if (i,n) not in pw: pw[i,n]=On if n==0 else pwr(i,n-1)*num[i][0]
        return pw[i,n]
    VP=[On]; UP=[On]
    for _ in range(vv): VP.append(VP[-1]*V)
    for _ in range(uu): UP.append(UP[-1]*U)
    r_=Zr
    for e,cc in g.items():
        t=S.constant(cc)
        for i in num:
            if e[i]: t*=pwr(i,e[i])
        r_+=t*VP[vv-e[5]-e[7]-e[8]-e[10]]*UP[uu-e[6]-e[9]]
    while vv:
        qq_,mm=divmod(r_,V)
        if mm!=0: break
        r_=qq_; vv-=1
    while uu and vv==0:
        qq_,mm=divmod(r_,U)
        if mm!=0: break
        r_=qq_; uu-=1
    return r_,vv,uu
t0=c+4*F if os.environ.get('CTL')!='1' else c+3*F
rh,vv,uu=frac(t0); print(f,'denominator V^%d U^%d'%(vv,uu),'degree',rh.total_degree(),flush=True); assert vv==0
pre=a4**(es[4]-1)*a5*(a6 if f=='i' else On); K=max(k_+2,uu); rh=rh*pre*U**(K-uu)
G={4:a4,5:a5,6:a6}; cols=[];un=[]; idx={4:0,5:1,6:2}; h_=dv*i2%p
for e in es:
    Ue=U.derivative(idx[e]); Fe=FF.derivative(idx[e])
    for m in itertools.product(range(dg+1),repeat=2 if f=='j' else 3):
        if sum(m)>dg: continue
        P=a4**m[0]*a5**m[1]*(a6**m[2] if f=='i' else On); Z=G[e]*P
        cols.append((Z.derivative(idx[e])*U*U-((k_+h_)%p)*Z*Ue*U-Z*(Fe*U-FF*Ue))*U**(K-k_-2)); un.append((e,m))
ds=[{tuple(map(int,e)):int(v) for e,v in z.to_dict().items()} for z in cols+[rh]]; keys={k:i for i,k in enumerate(sorted({k for z in ds for k in z}))}
M=nmod_mat(len(keys),len(ds),p)
for j,z in enumerate(ds):
    for k,v in z.items(): M[keys[k],j]=v
R,rk=M.rref(); n=len(un); last=next(j for j in range(n+1) if int(R[rk-1,j])!=0)
print('deg P',dg,'k',k_,'unknowns',n,'eqs',len(keys),'rank',rk,'TOTAL DERIVATIVE:',last!=n,'' if last==n else 'support %d'%sum(1 for i in range(rk) if int(R[i,n])!=0),flush=True)
