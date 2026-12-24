"""One-soft faces f3h C2, f3b E, f3e E at integer d (odd: exact DR block integrals mod p). python3 soft1.py d"""
import sys; d=int(sys.argv[1]); _d=str(d); sys.argv=['x',_d]
import hd0; from hd0 import Q as MQ
sys.argv=['x',_d,'1','0','1','1']; import hd1
sys.argv=['x','b','t']; import low_m_d as L     # low_m with the scaleless fit at dimension d
P=(1<<61)-1; iv=lambda a:pow(int(a)%P,P-2,P); h=iv(2)
def I(n,m,q):      # block integral of w^n x^m delta^q alpha_e V^(-d/2) e^(-x^2 V), divided by Gamma(3-d/2)
    s=(3-d*h)%P; g=1
    k=q-n
    for i in range(k): g=g*(s+i)%P
    for i in range(-k): g=g*iv(s-1-i)%P
    a=m-4+d+2*n-q; assert all(a+i for i in range(q+1)); r=g
    for i in range(q+1): r=r*iv(a+i)%P*(i if i else 1)%P
    return r
v=lambda z:z.v if hasattr(z,'v') else int(z)
from hd0 import Mof,swp,fc as fcQ,rhod,pm as pm_,pa as pa_,ps as ps_,ONE as ONE_,W1 as W1_,X1 as X1_
massA=lambda p:pm_(pa_(pm_(W1_,pa_(ONE_,ps_(X1_,fcQ))),rhod),Mof(p))      # M*(f_d/2 w + rho_d/2): on-shell mass part only
massB=lambda p:swp(massA(swp(p)))
Am,Bm=massA(hd1.c),massB(hd1.c); ABm=massA(Bm)
def integ(K):
    r={}
    for k,c in K.items(): r[k[4:6]]=(r.get(k[4:6],0)+v(c)*I(k[0],k[1],k[6])*I(k[2],k[3],k[7]))%P
    return {k:x for k,x in r.items() if x}
KH_=integ(hd1.red(hd1.lin((hd1.Cface(hd1.c,(0,1)),1),(hd1.Cface(Am,(1,)),-1),(hd1.Cface(Bm,(0,)),-1),(hd1.Cface(ABm,()),1)))); KH=KH_.get((0,2),0)
# true one-loop F2(d): F1aV0p labels (target alone and with its scaleless labels) -> polynomial in w,x -> DR
def oneloop(name,extra):
    import random as _r; from softC import means; from tr import tgt; rg=_r.Random(3)
    LL={}
    for l,cc in tgt(name): LL[tuple(l)]=LL.get(tuple(l),0)+sum(z*d**i for i,z in enumerate(cc))
    for l,z in extra.items(): LL[l]=LL.get(l,0)+z
    BB=[(n,m) for n in range(4) for m in range(7-n)]; rows=[]
    for _ in range(len(BB)+4):
        a1,a2=rg.randrange(1,P),rg.randrange(1,P); E_,U=means('1a',(1,2),[a1,a2],d); w=iv(U); X=a2*w%P
        rows.append([pow(w,n,P)*pow(X,m,P)%P for n,m in BB]+[sum(z*(-1)**(sum(l)%2)*E_(l) for l,z in LL.items())%P])
    from softC import lsolve
    s,ok,_=lsolve(rows); assert ok,name
    return sum(a*I(n,m,0) for a,(n,m) in ((s.get(i,0),b) for i,b in enumerate(BB)) if a)%P
F2d=oneloop('F1aV0p',{}); F2d_=oneloop('F1aV0p',{(1,0):4*d*(d-2)**2}); assert F2d==F2d_; FG=F2d
print('d',d,'f3h C2 keys after DR integration',set(KH_))
# F1[f2b] at this d
from hd0 import memo,inner,Aos,sel
def c2loop(F):
    V,m2_,nu,T=F.pr; V=[[a[0],a[1],0 if i!=2 else 1,a[3]] for i,a in enumerate(V)]; T=[(tuple(0 if i==2 else z for i,z in enumerate(a)),c) for a,c in T]
    memo.clear(); return inner(V[:2]+[[0,0,0,0]]+V[3:],[0]*3+list(m2_)[3:],T,P),nu
c1,nu1=c2loop(L.F2x('b','t')); A1=massA(c1); K1=hd1.red(hd1.lin((hd1.Cface(c1,(0,),1),1),(hd1.Cface(A1,(),1),-1)))
KB={}
for k,c in K1.items(): KB[k[4:6]]=(KB.get(k[4:6],0)+v(c)*I(k[0],k[1],k[6]))%P
KB={k:x for k,x in KB.items() if x}
print('F1[f2b] nu',nu1,'C2 keys',{k:bool(x) for k,x in KB.items()},'pointwise lower keys',{k[4:6] for k in K1})
def rr(x):
    for b in range(1,5000):
        a=(x*b+P//2)%P-P//2
        if abs(a)<10**7: return f'{a}/{b}'
    return '?'
assert set(KB)=={(0,1)}; kb=KB[(0,1)]   # label (1,2): D3^(3-2) in f2b, D3^(4-2) in f3h
print('  R_h = f3h C2 / (F2_1 * F1[f2b] C2) =',rr(KH*iv(FG)*iv(kb)%P),flush=True)
# f3b E, f3e E
import forest; import uv; from uv import *; from eik import eik
from fac import table
g=L.F2x('a','t'); raw_=forest.raw
for x,k,blk,sl,face2 in (('b','E',(2,6),(1,5),dict(C1=((1,),(5,)))),('e','E',(1,4),(0,3),dict(D=((0,),(3,))))):
    f=Fam(x,d); e=els(f)[k]; M,pr,pb,rest=table(f,e,blk,9,5,seed=9)
    gg,ee=blk; vals=[]; fc=(d*d-4)*iv(4)%P
    for j in range(len(pr)):
        rows=[]
        for i,p_ in enumerate(pb):
            VV=(p_[gg]+p_[ee])%P; w=iv(VV); X=p_[ee]*w%P; rows.append([w,w*X%P,1,X,X*X%P,X*X*X%P,M[i][j]*VV%P*VV%P])
        E=[r[:] for r in rows]
        for c in range(6):
            q=next(i for i in range(c,len(E)) if E[i][c]); E[c],E[q]=E[q],E[c]; z=iv(E[c][c]); E[c]=[a*z%P for a in E[c]]
            for i in range(len(E)):
                if i!=c: z=E[i][c]; E[i]=[(a-z*b)%P for a,b in zip(E[i],E[c])]
        assert not any(r[6] for r in E[6:]),'block polynomial basis too small'
        s=[E[i][6] for i in range(6)]; qs=4*iv(d+2)%P; mm=(s[0]+qs*s[1])*iv(1+qs*fc)%P; r2=(d-2)*h%P
        s2=[s[0]-mm,s[1]-mm*fc,s[2],s[3]-2*mm,s[4]-mm*(2*r2-1),s[5]+mm*r2]   # rho/2=x(2-x)(1+r2 x)=2x+(2r2-1)x^2-r2 x^3
        vals.append(sum(a*I(n,m,0) for a,(n,m) in zip(s2,((1,0),(1,1),(0,0),(0,1),(0,2),(0,3))))%P)
    # F1[f2a] one-soft face at the same rest point; lines of f2a: photons 0,1, electrons 3,4,5, tadpole 2
    ph,el=sl; out=[]
    mp_={0:0,1:1,3:3,4:4,5:5} if x=='b' else {0:0,2:1,3:3,5:4,6:5}
    s_=IRel(g,face2.popitem()[1][0],(mp_[el],)); al0=g.eng([0]*9,1)[3]
    for p_,y in zip(pr,vals):
        mu=[1]*9
        for a,b in mp_.items(): mu[b]=p_[a]*iv(al0[b])%P
        z,_,_=raw_(g,(s_,),[0]*9,1,2,mu); t2=al0[2]; w=z[1][0]*t2%P*t2%P
        e3=eik({el:2},{el:f.nu[el]},{el:(ph,)},p_); e2=eik({mp_[el]:2},{mp_[el]:g.nu[mp_[el]]},{mp_[el]:(mp_[ph],)},{mp_[a]:q for a,q in p_.items()})
        out.append(rr(y*iv(FG)%P*iv(e3)%P*iv(w)%P*e2%P))
    # soft variables: proportional to the plain label (1,2)?
    M2,q1,q2,_=table(f,e,sl,6,3,seed=5); prop=all((M2[i][j]*eik({el:2},{el:f.nu[el]},{el:(ph,)},q2[0])-M2[0][j]*eik({el:2},{el:f.nu[el]},{el:(ph,)},q2[i]))%P==0 for i in range(6) for j in range(3))
    print('f3'+x,k,'soft function = label (1,2):',prop,'| ratio (mass-subtracted, DR)/(F2_1 * F1[f2a] soft face) at 5 rest points:',out,flush=True)

# total one-soft F1 coefficient and the ring combination
