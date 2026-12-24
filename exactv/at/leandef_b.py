from leandef import *
def fam_b():
    line=[k1,k2,k3,k1,k12,k2,k23,k13,k23]; ext=[0,0,0,1,1,1,1,0,0]; lab=table(['SetECertF3bData0.lean','SetECertF3bData1.lean'],'f3bTarget')+table(['SetETraceCompletionABC.lean'],'f3bScalelessCompletion'); dl=table(['SetEF3bSharpTable.lean'],'bDel'); print('labels',len(lab),'insertion',len(dl))
    N=mean(lab,[1,1,1,2,2,3,2,0,0],line,ext); De=mean(dl,[1,1,0,2,2,3,0,0,0],line,ext); g=list(AT.gens()); v=['s11','s12','s22','t11','r0','n0','e00']; z,w,p,q,y,u,x=[a_[t] for t in v]; I=[AN.index(t) for t in v]
    psi=dict(m0=q-y*z,m1=z,m2=x*(1-z),r00=2*(p+y**2*w),r01=-2*y*w,r02=2*y*x*w,r11=2*w,r12=-2*x*w,r22=2*(u+x**2*w)); g2=[psi.get(n,G_) for n,G_ in zip(AN,g)]; Blk=lambda P:P.compose(*g2)
    fil=lambda P,f:AT.from_dict({e:c for e,c in P.to_dict().items() if f([int(t) for t in e])}); iz,iw,ip,iq,iy,iu,ix_=I; D=a_['d']
    opP=lambda P:fil(P,lambda e:e[4]+e[5]+e[6]==5); opB=lambda P:fil(P,lambda e:e[ip]==3); opA=lambda P:fil(P,lambda e:e[iu]==1)
    def dz(P): return AT.from_dict({tuple(0 if i==iz else t for i,t in enumerate(map(int,e))):c for e,c in P.to_dict().items() if int(e[iz])==1 and int(e[iw])==0})
    opE=lambda P:dz(P)*(2*z-z**2+D*w)
    L3=mean([([0,0,0,-1,-1,-1,0,0,0],[-1])],[0]*9,line,ext)   # E[D3 D4 D5]: sign (-1)^{sum t} = -1 compensated by the coefficient
    def opD(P): Q=AT.from_dict({tuple(0 if i in (iz,iq) else t for i,t in enumerate(map(int,e))):2*c for e,c in P.to_dict().items() if int(e[iz])==1 and int(e[iq])==2 and all(int(e[t])==0 for t in (iw,ip,iy))}); return Q*Blk(L3)
    def core(P,S): b=Blk(P); return dict(one=lambda:b,p=lambda:Blk(opP(P)),b=lambda:opB(b),d=lambda:opD(b),e=lambda:opE(b),be=lambda:opE(opB(b)),de=lambda:opE(opD(b)))[S]()
    CN={S:core(N,S) for S in ('one','p','b','d','e','be','de')}; CA={S:opA(P) for S,P in CN.items()}; IN={S:(Z if S in('p','d','de') else core(De,S)) for S in CN}; SC=dict(one=1,p=1,b=1,d=iv(16),e=h,be=h,de=iv(32)); NM=dict(one='',p='P',b='B',d='D',e='E',be='BE',de='DE'); print('Lean: insertion monomials',{S:len(P.to_dict()) for S,P in IN.items()})
    AN_={'':'A','P':'PA','B':'BA','D':'AD','E':'AE','BE':'ABE','DE':'ADE'}
    def terms(al,d):
        V=al[2]+al[6]; X_=al[6]*iv(V)%PR
        for S in CN:
            for a in (0,1):
                W=al[0]+al[3]+(0 if S=='p' else al[4]); qq=(al[3]+(0 if S=='p' else al[4]))*iv(W); yy=0 if S=='p' else al[4]*iv(W); tau=S in('one','p','d'); rho_=(not a) and S in('one','p','b')
                Tt=al[1]+al[4]+al[5]+rho_*al[2]*al[6]*iv(V) if S=='p' else al[1]+al[5]+tau*al[4]*(al[0]+al[3])*iv(W)+rho_*al[2]*al[6]*iv(V)
                zz=0 if S=='p' else (al[5]+tau*al[4]*al[0]*iv(W)+rho_*al[2]*al[6]*iv(V))*iv(Tt); pt=dict(zip(I,[zz,iv(2*Tt),iv(2*W),qq,yy,iv(2*V),X_])); pt[0]=d
                def E(P):
                    t=0
                    for e,c in P.to_dict().items():
                        r=int(c.p)*iv(int(c.q))
                        for i,k in enumerate(e):
                            if k: r=r*pow(pt[i]%PR,int(k),PR)%PR
                        t+=r
                    return t%PR
                EO=al[1]+W*qq*qq if S=='p' else al[0]+Tt*zz*zz if S in('b','be') else W*qq*qq+Tt*zz*zz; EA=V*X_*X_; U=V*W*Tt%PR; sc=SC[S]
                if not a: yield (NM[S] or '1',(EO+(al[2] if S=='p' else EA))%PR),sc*E(CN[S])%PR,U
                else:
                    i_=E(IN[S]); ff=(2+(d*d-4)*X_*h)*iv(V); rr=X_*(2-X_)*(2+(d-2)*X_); yield (AN_[NM[S]]+':os',(EO+EA)%PR),sc*i_*(ff+rr)%PR,U; yield (AN_[NM[S]],(EO+al[2])%PR),sc*E(CA[S])%PR,U; yield (AN_[NM[S]]+':fw',(EO+al[2])%PR),-sc*i_*ff%PR,U
    return terms
cmp('f3b.json',fam_b())
