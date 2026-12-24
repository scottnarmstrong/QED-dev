"""f3h with on-shell mass subtraction (also inside soft blocks) and two-order soft subtraction of photon 0."""
from h2 import *
def leadpoly(Pol,ln,u):
    m=order(Pol,[u[i] for i in ln]); return {x:y for x,y in Pol.items() if sum(a*u[i] for a,i in zip(x,ln))==m}
def contrib(f,els,C,w,seed):
    """dict order->coef for forest els (plus t^0 part along u_C if C), Phi-constant series p0"""
    al=f.eng([0]*9,seed)[3]; os_=[e for e in els if getattr(e,'os',None)]; irs=[e for e in els if e.kind=='IR']; tot={}
    bl=blocks(f,els); uC=C.u if C else [0]*9
    p0={};p1={}
    for b in bl:
        U,Fp=f.uf(b); ln=sorted(b); m,a0,a1=bip(U,ln,w,uC,al); n,b0,b1=bip(Fp,ln,w,uC,al)
        if not C: a1={};b1={}
        q0=lm(b0,linv(a0),12); q1=la(lm(b1,linv(a0),12),lm(lm(b0,a1,40),lpow(a0,-2),12),-1)
        if n==m: p0=la(p0,q0);p1=la(p1,q1)
        elif n==m+1: p1=la(p1,q0)
    for r in range(len(os_)+1):
        for sub in itertools.combinations(os_,r):
            soft=[e for e in sub if any(e.set<=d.set for d in irs)]; off=set().union(*[e.set for e in soft]) if soft else set()
            dirv=[sum(e.u[j] for e in els if e.kind=='UV')+sum(0 if j in off else e.u[j] for e in irs) for j in range(9)]
            pre={0:1}; w2=list(w)
            for e in sub:
                g_,q_=e.os; w2[g_]=w2[q_]=0
                if e in soft: rho={w[q_]-3*w[g_]:2*al[q_]*pow(inv(al[g_]),3,P)%P}
                else:
                    U_=L({w[g_]:al[g_],w[q_]:al[q_]}) if w[g_]!=w[q_] else L({w[g_]:al[g_]+al[q_]})
                    x=lm({w[q_]:al[q_]},linv(U_),14); rho=lm(lm(la({0:1},x),x,14),lm(la({0:2},x,-1),lpow(U_,-2),14),14)
                pre=lm(pre,{o+w[g_]+2*w[q_]:c for o,c in rho.items()},14)
            for ch in itertools.product((0,1),repeat=len(sub)):
                mu=[1]*9; fac=1
                for e,c_ in zip(sub,ch):
                    g_,q_=e.os; xs=[m*al[q_]*inv(al[g_]+m*al[q_])%P for m in (2,3)]; U3=[pow(al[g_]+m*al[q_],3,P) for m in (2,3)]
                    A=[(1+3*z)%P for z in xs]; B=[(3*z-2)%P for z in xs]; dt=(A[0]*B[1]-A[1]*B[0])%P
                    fac=fac*(B[1]*U3[0] if c_==0 else -B[0]*U3[1])*inv(dt)%P; mu[q_]=(2,3)[c_]
                T=MM*MM if C else MM
                W=[w2[j]+(MM*uC[j] if C else 0)+T*dirv[j] for j in range(9)]
                a={-1:{},0:{}}
                for v,c in f.englist(W,seed,4,mu).items():
                    e0=((v+MM//4)%MM)-MM//4; z=(v-e0)//MM
                    if C: e1=((z+MM//4)%MM)-MM//4; e2=(z-e1)//MM
                    else: e1=0; e2=z
                    assert e2>=-len(soft),(e2,e1,W)
                    if e2==-len(soft) and e1<=0:
                        assert e1>=-1,(e1,W); a[e1][e0]=c
                Ux0={0:1};Ux1={}; mua=[x*y%P for x,y in zip(al,mu)]
                for b in bl:
                    ln=sorted(b); m,a0,a1=bip(leadpoly(f.uf(b)[0],ln,dirv),ln,w2,uC,mua)
                    if not C: a1={}
                    Ux1=la(lm(Ux1,a0,40),lm(Ux0,a1,40)); Ux0=lm(Ux0,a0,40)
                sh=-2*min(Ux0); aa={e:{o-sh:c for o,c in a[e].items()} for e in a}
                i2=lpow(Ux0,-2); full0=la(lm(aa[0],i2),lm(lm(aa[-1],Ux1,30),lpow(Ux0,-3)),-2)
                full0=la(full0,lm(lm(aa[-1],i2),p1),-1)
                tot=la(tot,lm({k_:v*fac%P for k_,v in full0.items()},pre))
    return tot,p0
def study4(f,F1,F2,C,label,k=6,seed=1):
    allf=F1+[c+(C,) for c in F2]; rs=enumrays(fanpolys(f,allf),6,8); t=time.time(); tv=testvecs(f,allf,rs); mn=99;bad=0
    al=f.eng([0]*9,seed)[3]
    for w in tv:
        grp={}
        for els,cc in [(e,None) for e in F1]+[(e,C) for e in F2]:
            ec=els+((cc,) if cc else ())
            if ordphi(f,ec,w)<0: continue
            tot,p0=contrib(f,els,cc,w,seed)
            if not tot: continue
            dd=lexp({o:c for o,c in p0.items() if o>0}); o_,q=damp(f,ec,w,al,k); tot=lm(lm(tot,dd),{o_+i:c for i,c in enumerate(q)})
            lead=1
            for b in blocks(f,ec): lead=lead*pser(f.uf(b)[0],sorted(b),w,al)[1][0]%P
            g=grp.setdefault((p0.get(0,0),lead),{})
            for o,c in tot.items(): g[o]=(g.get(o,0)+(-1)**len(ec)*c)%P
        b=99;raw_=99
        for g in grp.values():
            raw_=min([raw_]+list(g)); b=min([b]+[o for o in g if g[o]])
        mn=min(mn,b)
        if b<=0: bad+=1; print('    ',[w[i] for i in f.L],'margin',b,'termwise',raw_,flush=True)
    print(label,f.F['name'],'forests',len(allf),'rays',len(rs),'vectors',len(tv),'min margin',mn,'nonpositive',bad,round(time.time()-t,1),'s',flush=True)
if __name__=='__main__':
    f=FamL('h'); e=els(f)
    for k in 'AB': e[k].os=tuple(sorted(e[k].set))
    C=e['C']; N=lambda s:named(e,s)
    for a,b in (("1 A B AB",""),("1 A B AB","1 A B AB"),("1 A B AB D AD BD ABD E AE BE ABE","1 A B AB D AD BD ABD E AE BE ABE")):
        try: study4(f,N(a),N(b) if b else [],C,'['+a+'] C['+b+']')
        except AssertionError as x: print('ASSERT',x,flush=True)
