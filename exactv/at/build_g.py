"""final f3g data: full term in the loop basis (k0,k1,-(q5)), order -1 monomials rewritten with u0=r00+r01, u1=r01+r11"""
exec(open('basis_g.py').read().split("if __name__")[0])
from fractions import Fraction as Fr
def full_term(rewrite=True):
    V_=rebase(V,(0,1,5),(1,1,1)); E,k,bad=test(V_); at=atoms_of(V_); ren={z:z for z in AN[1:10]}; T1={}
    D=ATd(E); N1=num(D); 
    ats={z:(at[z],'UG') for z in AN[1:10]}; ats['u0']=(padd(at['r00'],at['r01']),'UG'); ats['u1']=(padd(at['r01'],at['r11']),'UG')
    if rewrite:
        w=bad[0][2]; assert len(bad)==1; oU=order(UG,w); oA=[order(at[z],w)-oU for z in AN[1:10]]; base=sum(a*b for a,b in zip(NU,w))-2*oU
        lo={e:c for e,c in D.items() if base+sum(a*b for a,b in zip(e[1:10],oA))<0}; rest={e:c for e,c in D.items() if e not in lo}
        # use s11,s12 as stand-ins for u0,u1
        L=AT.from_dict({e:fmpq(*c) for e,c in lo.items()}); g=list(AT.gens()); I=lambda z:AN.index(z); s0,s1=a_['s11'],a_['s12']
        g[I('r01')]=s0-a_['r00']; g[I('r11')]=s1-s0+a_['r00']; L2=L.compose(*g); assert L2.compose(*[a_['r00']+a_['r01'] if z=='s11' else a_['r01']+a_['r11'] if z=='s12' else a_[z] for z in AN])==L
        N1=num(rest); N2=num(ATd(L2),dict(s11='u0',s12='u1'))
        for m,c in N2.items():
            t=N1.setdefault(m,{})
            for k_,v in c.items(): t[k_]=t.get(k_,0)+v
    return N1,ats
N1,ats=full_term()
for z in list(AT_):
    if AT_[z][1]=='UG': del AT_[z]
AT_.update(ats); TERMS[0]=('1','U:G',Fb('G'),N1,1)
for i,(nm,U,ex,N_,s) in enumerate(TERMS): TERMS[i]=(nm,U,ex,{m:{k:v for k,v in c.items() if v} for m,c in N_.items() if any(c.values())},s)
