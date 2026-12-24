"""f3h: two-order soft subtraction. T_C acts on X=(1-O_A)(1-O_B)... as the t^0 coefficient along u_C (t^-1 parts cancel in the forest sum)."""
import os; os.environ['LIST']='1'
import forest; from run2 import *
src=open('forest.py').read()
def L(d): return {k:v%P for k,v in d.items() if v%P}
LIM=6
def lm(a,b,lim=LIM): 
    r={}
    for i,x in a.items():
        for j,y in b.items():
            if i+j<=lim: r[i+j]=(r.get(i+j,0)+x*y)%P
    return L(r)
def la(a,b,c=1):
    r=dict(a)
    for k,v in b.items(): r[k]=(r.get(k,0)+c*v)%P
    return L(r)
def linv(a,n=12):
    o=min(a); i0=inv(a[o]); r=[i0]
    for k in range(1,n): r.append(-i0*sum(a.get(o+j,0)*r[k-j] for j in range(1,k+1))%P)
    return {i-o:v for i,v in enumerate(r) if v}
def lpow(a,k):
    b=a if k>=0 else linv(a); r={0:1}
    for _ in range(abs(k)): r=lm(r,b,30)
    return r
def lexp(a): # exp(-a), a orders>=1
    r={0:1}; t={0:1}
    for k in range(1,8): t=lm(t,{i:-v*inv(k)%P for i,v in a.items()}); r=la(r,t)
    return r
def bip(Pol,lines,w,uC,al):
    """leading and next coefficient along uC of a polynomial: (order m, {s-series},{s-series})"""
    m=order(Pol,[uC[i] for i in lines]); r=[{},{}]
    for mo,co in Pol.items():
        e=sum(a*uC[i] for a,i in zip(mo,lines))-m
        if e<2:
            s=sum(a*w[i] for a,i in zip(mo,lines)); t=co
            for a,i in zip(mo,lines): t=t*pow(al[i],a,P)%P
            r[e][s]=(r[e].get(s,0)+t)%P
    return m,L(r[0]),L(r[1])
class FamL(Fam):
    def __init__(s,x):
        s_p=subprocess.Popen
        super().__init__(x); s.p.stdin.close(); s.p.wait()
        s.p=subprocess.Popen(['./engl','1'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        V,m2,nu,T=s.pr
        q=' '.join(str(z) for r in V for z in r)+'\n'+' '.join(map(str,m2))+'\n'+' '.join(map(str,nu))+'\n%d %d\n'%(4,len(T))
        s.p.stdin.write(q+'\n'.join(' '.join(map(str,a))+' '+str(c) for a,c in T)+'\n')
    def englist(s,W,seed,cut,mu):
        key=('L',tuple(W),seed,cut,tuple(mu))
        if key not in s.cache:
            s.p.stdin.write('%d %d %d %d '%(cut,seed,MM,forest.XX)+' '.join(map(str,W))+' '+' '.join(map(str,mu))+'\n'); s.p.stdin.flush()
            s.p.stdout.readline(); b=s.p.stdout.readline().split(); i=b.index('L')
            s.cache[key]={int(z.split(':')[0]):int(z.split(':')[1]) for z in b[i+1:]}
        return s.cache[key]
    def eng(s,W,seed,cut=2,mu=(1,)*9):
        key=(tuple(W),seed,cut,tuple(mu))
        if key not in s.cache:
            s.p.stdin.write('%d %d %d %d '%(cut,seed,MM,forest.XX)+' '.join(map(str,W))+' '+' '.join(map(str,mu))+'\n'); s.p.stdin.flush()
            a=list(map(int,s.p.stdout.readline().split())); b=s.p.stdout.readline().split(); b=b[:b.index('L')]
            s.cache[key]=(a,list(map(int,b[1:1+K])),list(map(int,b[2+K:2+2*K])),list(map(int,b[3+2*K:])))
        return s.cache[key]
def termC(f,els,C,w,seed,k=4):
    """t^0 coefficient along u_C of the forest term `els`, with the damping of C; dict order->coef, key"""
    al=f.eng([0]*9,seed)[3]; os_=[e for e in els if getattr(e,'os',None)]; tot={}
    # composite: C at level M, the other elements at level M^2
    def rawl(w2,mu):
        W=[w2[j]+MM*C.u[j]+MM*MM*sum(e.u[j] for e in els) for j in range(9)]
        l=f.englist(W,seed,4,mu); a={-1:{},0:{}}
        for v,c in l.items():
            e0=((v+MM//2)%MM)-MM//2; e1=(v-e0)//MM
            assert e1>=-1,(e1,W); 
            if e1<=0: a[e1][e0]=c
        return a
    # U and Phi of the forest `els` expanded along u_C at w
    u0={0:1};u1={};p0={};p1={}
    bl=blocks(f,els); oC=0
    for b in bl:
        U,Fp=f.uf(b); ln=sorted(b); m,a0,a1=bip(U,ln,w,C.u,al); n,b0,b1=bip(Fp,ln,w,C.u,al)
        u1=la(lm(u1,a0,40),lm(u0,a1,40)); u0=lm(u0,a0,40)
        assert n-m>=0
        q0=lm(b0,linv(a0),12); q1=la(lm(b1,linv(a0),12),lm(lm(b0,a1,40),lpow(a0,-2),12),-1)
        if n==m: p0=la(p0,q0);p1=la(p1,q1)
        elif n==m+1: p1=la(p1,q0)
    for r in range(len(os_)+1):
        for sub in itertools.combinations(os_,r):
            pre={0:1}; w2=list(w)
            for e in sub:
                g_,q_=e.os; w2[g_]=w2[q_]=0
                U_=L({w[g_]:al[g_],w[q_]:al[q_]}) if w[g_]!=w[q_] else L({w[g_]:al[g_]+al[q_]})
                x=lm({w[q_]:al[q_]},linv(U_),12); rho=lm(lm(la({0:1},x),x,12),lm(la({0:2},x,-1),lpow(U_,-2),12),12)
                pre=lm(pre,{o+w[g_]+2*w[q_]:c for o,c in rho.items()},12)
            for ch in itertools.product((0,1),repeat=len(sub)):
                mu=[1]*9; fac=1
                for e,c_ in zip(sub,ch):
                    g_,q_=e.os; xs=[m*al[q_]*inv(al[g_]+m*al[q_])%P for m in (2,3)]; U3=[pow(al[g_]+m*al[q_],3,P) for m in (2,3)]
                    A=[(1+3*z)%P for z in xs]; B=[(3*z-2)%P for z in xs]; dt=(A[0]*B[1]-A[1]*B[0])%P
                    fac=fac*(B[1]*U3[0] if c_==0 else -B[0]*U3[1])*inv(dt)%P; mu[q_]=(2,3)[c_]
                a=rawl(w2,mu)
                # U at the auxiliary points: E only is needed; U^-2 belongs to the original split
                Ux0={0:1};Ux1={}; mua=[x*y%P for x,y in zip(al,mu)]
                for b in bl:
                    m,a0,a1=bip(f.uf(b)[0],sorted(b),w2,C.u,mua); Ux1=la(lm(Ux1,a0,40),lm(Ux0,a1,40)); Ux0=lm(Ux0,a0,40)
                # engine order includes -2 ordU(lead); strip it and put the true U^-2 series
                sh=-2*min(Ux0); aa={e:{o-sh:c for o,c in a[e].items()} for e in a}
                i2=lpow(Ux0,-2); full0=lm(aa[0],i2); full0=la(full0,lm(lm(aa[-1],Ux1,30),lpow(Ux0,-3)),-2)
                fullm=lm(aa[-1],i2); full0=la(full0,lm(fullm,p1),-1)
                tot=la(tot,lm({k_:v*fac%P for k_,v in full0.items()},pre))
    return tot,p0,u0
def study2(f,F1,F2,C,label,seeds=(1,)):
    rs=enumrays(fanpolys(f,F1+[c+(C,) for c in F2]),6,8); print(label,'rays',len(rs),'max',max(map(max,rs)),flush=True); t=time.time()
    allf=F1+[c+(C,) for c in F2]; tv=testvecs(f,allf,rs); mn=99;bad=0
    for w in tv:
        grp={}
        for els in F1:
            if ordphi(f,els,w)<0: continue
            r=term(f,els,w,1)
            if r is None: continue
            v,ser,ph0,ul=r; g=grp.setdefault((ph0,ul),{})
            for i,z in enumerate(ser): g[v+i]=(g.get(v+i,0)+(-1)**len(els)*z)%P
        for els in F2:
            ec=els+(C,)
            if ordphi(f,ec,w)<0: continue
            tot,p0,u0=termC(f,els,C,w,1)
            if not tot: continue
            al=f.eng([0]*9,1)[3]
            dd=lexp({o:c for o,c in p0.items() if o>0}); o_,q=damp(f,ec,w,al,4); tot=lm(lm(tot,dd),{o_+i:c for i,c in enumerate(q)})
            lead=1
            for b in blocks(f,ec): lead=lead*pser(f.uf(b)[0],sorted(b),w,al)[1][0]%P
            g=grp.setdefault((p0.get(0,0),lead),{})
            for o,c in tot.items(): g[o]=(g.get(o,0)+(-1)**len(ec)*c)%P
        b=99;raw_=99
        for g in grp.values():
            nz=[o for o in g if g[o]]; raw_=min([raw_]+list(g)); b=min([b]+nz)
        mn=min(mn,b)
        if b<=0: bad+=1; print('    ',[w[i] for i in f.L],'margin',b,'termwise',raw_,flush=True)
    print(label,f.F['name'],'forests',len(allf),'vectors',len(tv),'min margin',mn,'nonpositive',bad,round(time.time()-t,1),'s',flush=True)
if __name__=='__main__':
    f=FamL('h'); e=els(f)
    for k in 'AB': e[k].os=tuple(sorted(e[k].set))
    C=e['C']; N=lambda s:named(e,s)
    study2(f,N('1 A B AB'),N('1 A B AB'),C,'UVos+C')
    a='1 A B AB D AD BD ABD E AE BE ABE'
    study2(f,N(a),N(a),C,'UVos+(D,E)x(A,B)+C')
