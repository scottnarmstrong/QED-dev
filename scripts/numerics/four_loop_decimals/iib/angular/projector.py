"""The projector onto F2(0) applied to a chain of propagators of a two-loop vertex graph."""
import sys; sys.dont_write_bytecode=True
import dirac_trace as TR
from flint import fmpq
tr,expand,dot,DEN,d,one,zero,h=TR.tr,TR.expand,TR.dot,TR.DEN,TR.d,TR.one,TR.zero,TR.h
def project2(chain,slots):
    res={}; props=[i for i,t in enumerate(chain) if isinstance(t,tuple)]; base=[chain[i][1] for i in props]
    def den(ps):
        e=[0]*5
        for v in ps: e[DEN[v]]+=1
        return tuple(e)
    def add(dn,w,coef):
        s=zero
        for x in expand(w): s+=tr(x)
        res[dn]=res.get(dn,zero)+coef*s
    A=('S','p'); K=8*(d-1)
    for i in slots:
        v=chain[i][1]; G=chain[:i]+[('S',v),'m',('S',v)]+chain[i+1:]; dn=den(base+[v]); Gp=['p' if t=='m' else t for t in G]
        for L_,R_ in ((['p'],[A]),([A],['p'])):
            add(dn,L_+['m']+R_+G,-K*fmpq(1,16)); add(dn,L_+R_+Gp,K*fmpq(1,16))
        add(dn,[A,'m',A]+G,K*fmpq(1,8)); add(dn,[A,A]+Gp,-K*h*(fmpq(3,8)+(d-2)*fmpq(1,4)))
        add(dn,['e','m','e']+G,-one); add(dn,['e','e']+Gp,one); add(dn,['p','m','p']+G,one); add(dn,['p','p']+Gp,-one)
        for j in props:
            for side in ((+1,-1) if j==i else ((+1,) if j<i else (-1,))):
                vj=chain[j][1]; Sv=('S',v); Sj=('S',vj)
                def build(repl):  # repl: tokens for the differentiated propagator
                    if j==i: mid=(repl+['m',Sv] if side>0 else [Sv,'m']+repl); return chain[:i]+mid+chain[i+1:]
                    ct=[]
                    for q,t in enumerate(chain):
                        if q==i: ct+=[Sv,'m',Sv]
                        elif q==j: ct+=repl
                        else: ct.append(t)
                    return ct
                cf=-h*side
                for sgn,L_,R_ in ((1,[A],['N']),(-1,['N'],[A])):
                    for nu in (0,1):
                        for mm in (0,1):
                            f=fmpq(sgn*2)*cf*(-1)**(nu+mm)
                            def go(ct,Nn,dn_,fac):
                                pr=[Nn if t=='N' else t for t in L_]+(['m'] if mm==0 else [])+[Nn if t=='N' else t for t in R_]
                                w=pr+ct
                                if mm: w=['p' if t=='m' else t for t in w]
                                add(dn_,w,fac)
                            dfull=den(base+[v,vj]); dred=dn
                            if nu==0:
                                go(build([Sj]),vj,dfull,2*f*one)          # 2 v^n with gamma_n in the projector -> slash v
                                go(build(['n']),'n',dred,-f*one)
                            else:
                                go(build([Sj]),'p',dfull,2*f*dot[(vj,'p')])
                                go(build(['p']),'p',dred,-f*one)
    return res
