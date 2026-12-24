"""Nested soft terms T_D T_C: soft photon s1 (the C photon) expanded first (C scaling: k1 ~ lam1), then the D scaling (k1, k2 ~ lam).
Variables k1=kap1, k2=kap2, D1, D2, q12=k1.k2, t1, t2, L, E; D12 = D2 + D1 + 2 q12 is expanded around D2 (k1 << k2).
Orders: omC = 2 + wC, wC: kap1 2, D1 1, t1 1, q12 1;  omD = 4 + wD, wD: kap 2, D 1, q12 2, t 1.  Keeps omC <= 0 and omD <= 0.
Structures: (omC, omD, a1, a2, c1, c2, e12) = kap1^a1 kap2^a2 D1^c1 D2^c2 q12^e12 (photons 1/kap1 1/kap2 implicit)."""
from core import *
from lower import Graph
from flint import nmod_mpoly_ctx
from face_ss import lavg
VN=['k1','k2','D1','D2','q','t1','t2','L','E']
WC=(2,0,1,0,1,1,0,0,0); WD=(2,2,1,1,2,1,1,0,0)
X=nmod_mpoly_ctx.get(VN,modulus=P); k1,k2,D1,D2,q,t1,t2,Lv,Ev=X.gens(); one=X.from_dict({(0,)*9:1}); H=H2
w=lambda e,W:sum(a*b for a,b in zip(e,W))
def tr_(p,A,B): return X.from_dict({e:c for e,c in p.to_dict().items() if w(e,WC)<=A and w(e,WD)<=B})
class FaceNest:
    def __init__(s,d,M): s.d=d; s.M=M%P; s.I=One(M,d)
    def graph(s,seg,vert,roles,kind='p',mupos=None,extra=None):
        """extra: soft structures [(c,a,n)] of a factor in k2 alone (Sigma_os of an s2 self-energy row); the graph then has no s2 loop."""
        nl=max(v for v in vert if v!='I')+1; g=Graph(nl,seg,vert); N=g.run(kind,mupos); d=s.d
        k1p=(k1-D1)*H; k2p=(k2-D2)*H; lp=(Lv-Ev)*H; ts={'s1':t1,'s2':t2}; kp={'s1':k1p,'s2':k2p}
        sub={}
        for i in range(nl):
            for j in range(i,nl):
                ri,rj=roles.get(i),roles.get(j)
                if ri is None or rj is None: v=0*one
                elif ri==rj: v={'s1':k1,'s2':k2,'h':Lv}[ri]
                elif {ri,rj}=={'s1','s2'}: v=q
                else:
                    sr=ri if ri!='h' else rj; v=ts[sr]+kp[sr]*lp
                sub['s%d%d'%(i,j)]=v
            r=roles.get(i); sub['s%dp'%i]=0*one if r is None else (lp if r=='h' else kp[r])
        names=g.R.names(); Y=nmod_mpoly_ctx.get(names[1:],modulus=P); subs=[sub[n] for n in names[1:]]
        res=defaultdict(lambda:defaultdict(int)); n_=(d-1)%P; hard='h' in roles.values()
        l2p=Lv-lp**2; k1T=k1-k1p**2; k2T=k2-k2p**2; k12T=q-k1p*k2p
        for key,pol in N.items():
            cnt=defaultdict(int)
            for qq in key: cnt[tuple(sorted(roles[i] for i in qq))]+=1
            n1=cnt.get(('s1',),0); n2=cnt.get(('s2',),0); m12=cnt.get(('s1','s2'),0)
            A=n1-2
            if A<0: continue
            off2=n2+(m12+A if m12 else 0); B=n1+off2-4
            if extra: B=n1-4-min(2*a_-n_ for _,a_,n_ in extra)
            if B<0: continue
            dd={}
            for e,c in pol.to_dict().items():
                v=int(c.p)*iv(int(c.q))%P*pow(d,int(e[0]),P)%P; kk=tuple(int(x) for x in e[1:]); dd[kk]=(dd.get(kk,0)+v)%P
            num=tr_(Y.from_dict({kk:v for kk,v in dd.items() if v}).compose(*subs),A,B)
            if m12:
                dl=D1+2*q; ser=0*one; pw=one
                for j in range(A+1): ser+=binom(-m12,j)*pw*D2**(A-j); pw=tr_(pw*dl,A,B+A)
                num=tr_(num*ser,A,B)
            offE=0
            for lab,m in cnt.items():
                if 'h' not in lab: continue
                sl=tuple(x for x in lab if x!='h')
                if not sl: offE+=m; continue
                dl=sum((ts[x]+kp[x]*lp for x in sl),0*one)*2+(D1 if 's1' in sl else 0*one)+(D2 if 's2' in sl else 0*one)+(2*q if len(sl)==2 else 0*one)
                J=B; ser=0*one; pw=one
                for j in range(J+1): ser+=binom(-m,j)*pw*Ev**(J-j); pw=tr_(pw*dl,A,B)
                num=tr_(num*ser,A,B); offE+=m+J
            for e,c in num.to_dict().items():
                a1,a2,c1,c2,e12,x1,x2,eL,eE=e
                oC=2+w(e,WC)-n1; oD0=4+w(e,WD)-n1-off2
                if oC>0: continue
                for cx,ax,nx in (extra or [(1,0,0)]):
                  oD=oD0+(2*ax-nx if extra else 0); a2x=a2+(ax if extra else 0); c2x=c2-(nx if extra else 0)
                  if oD>0: continue
                  for wt_,pl,q1,q2,qm in lavg(x1,x2,n_):
                    sp_=k1T**q1*k2T**q2*k12T**qm; hp=(l2p**pl)*Lv**eL*Ev**eE
                    for es,cs in sp_.to_dict().items():
                        sk=(oC,oD,es[0]+a1,es[1]+a2x,es[2]+c1-n1,es[3]+c2x-off2,es[4]+e12)
                        for eh,chh in hp.to_dict().items():
                            if hard: r=s.I.J(eh[7],offE-eh[8]); vec={i:x for i,x in enumerate(r) if x}
                            else: assert eh[7]==0 and eh[8]==0; vec={'1':1}
                            for i,x in vec.items(): res[sk][i]=(res[sk][i]+cx*c%P*wt_%P*cs%P*chh%P*x)%P
        return res
