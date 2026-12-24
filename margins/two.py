"""Two-loop check: crossed (f2a) and rainbow/ladder (f2b) families embedded with a decoupled massive tadpole loop."""
import random
src=open('chk2.py').read().split("def one(")[0]; exec(src)
from fan import rank1
import forest; from forest import *
from compl_util import isz
q_=536870909
def fam2(c):
    n='f2'+c; qd,cs,z=family(R+f'ThreeLoopE/SetECertF2{c}Family.lean',n)
    D=defs([R+f'ThreeLoopE/SetECertF2{c}V0p.lean'],n+r'V0pTarget_\d+'); T=[t for k in sorted(D) for t in D[k]]
    V=[]
    for q in qd:
        i=next(i for i in range(3) if q[i][i]); V.append([q[i][j] for j in range(3)])
    F=dict(name=n,zero=z,T=[t for t in T if not any(all(t[0][i]<=0 for i in S) for S in z)])
    seg,ph=dict(a=([2,3,4],[0,1,0,1]),b=([2,3,2],[0,1,1,0]))[c]; m2=[abs(x) for x in cs]
    Vt=[[-x for x in v] if v[2]==-1 else v for v in V]; pm=q_; h=pow(2,pm-2,pm); iv=lambda a:pow(int(a)%pm,pm-2,pm); rng=random.Random(4)
    H=(E4+g[0])%pm
    def pt():
        k=[[rng.randrange(pm) for _ in range(4)] for _ in range(2)]+[[1,0,0,0]]
        mom=[[sum(Vt[i][r]*k[r][m] for r in range(3))%pm for m in range(4)] for i in range(5)]
        D=[(dot(v,v)-m2[i])%pm for i,v in enumerate(mom)]; y=0
        for j in range(3):
            sl_=[seg[i] if i<=j else seg[i-1] for i in range(4)]; S=[(sl(mom[s])+E4)*iv(D[s])%pm for s in sl_]
            it=iter(range(4)); vert=[None if i==j+1 else next(it) for i in range(5)]
            def line(Sl,mu):
                t=np.zeros((4,4),dtype=np.int64)
                for a in itertools.product(range(4),repeat=2):
                    M=E4
                    for i in range(5):
                        M=mm(g[mu] if vert[i] is None else g[a[ph[vert[i]]]],M)
                        if i<4: M=mm(Sl[i],M)
                    t=(t+met[a[0]]*met[a[1]]*M)%pm
                return t
            V0=[line(S,mu) for mu in range(4)]
            for a in range(1,4):
                for mu in range(4):
                    W=0
                    for i in range(4):
                        Sl=list(S); Sl[i]=mm(S[i],g[a],S[i])*((h if i<=j else -h)%pm)%pm; W=(W+line(Sl,mu))%pm
                    B=(gl[mu]@g[a]-g[a]@gl[mu])%pm
                    y-=tr(mm(mm(H,B,H),W))+h*tr(mm((mm(H,B,g[a])-mm(g[a],B,H))%pm,V0[mu]))
            for mu in range(4): y-=9*tr(mm(mm(H,gl[mu],H),V0[mu]))
        return y*iv(D[0]*D[1])%pm,D
    lo=[min(t[0][i] for t in F['T']) for i in range(5)]; hi=[max(t[0][i] for t in F['T']) for i in range(5)]
    lo=[min(a,0) for a in lo]
    unk=[l for l in itertools.product(*[range(a-1,b+1) for a,b in zip(lo,hi)]) if any(all(l[i]<=0 for i in S) for S in z) and 1<=sum(l)<=7]
    ex=lambda D,l:__import__('functools').reduce(lambda a,b:a*b%pm,[pow(d if e<=0 else iv(d),abs(e),pm) for d,e in zip(D,l)])
    rows=[]
    for _ in range(len(unk)+5):
        y,D=pt(); rows.append([ex(D,l) for l in unk]+[(y-sum(ev(cc,4)*ex(D,l) for l,cc in F['T']))%pm])
    A=np.array(rows,dtype=np.int64); r0=0;pv=[]; N=len(unk)
    for cc in range(N):
        q=next((i for i in range(r0,len(A)) if A[i,cc]),None)
        if q is None: continue
        A[[r0,q]]=A[[q,r0]]; A[r0]=A[r0]*iv(A[r0,cc])%pm
        o=[i for i in range(len(A)) if i!=r0 and A[i,cc]]; A[o]=(A[o]-A[o,cc][:,None]*A[r0][None]%pm)%pm; pv.append(cc); r0+=1
    S=[(list(unk[cc]),int((A[i,N]+pm//2)%pm-pm//2)) for i,cc in enumerate(pv) if A[i,N]]
    print(n,'labels',len(F['T']),'unknown scaleless',N,'rank',r0,'consistent',not A[r0:,N].any(),'nonzero',len(S),'max',max(abs(v) for _,v in S))
    # embed: lines 0,1 photons, 2 tadpole (k3^2+1), 3..5 = family lines 2,3,4, 6..8 ISPs
    up=lambda v:[v[0],v[1],0,v[2]]
    Ve=[up(V[0]),up(V[1]),[0,0,1,0],up(V[2]),up(V[3]),up(V[4]),[1,0,1,0],[0,1,1,0],[0,0,1,1]]
    me=[0,0,1,1,1,m2[4],0,0,0]
    lab=lambda l:[l[0],l[1],3,l[2],l[3],l[4],0,0,0]
    return dict(name=n,quad=[[[v[i]*v[j] for j in range(4)] for i in range(4)] for v in Ve],const=me,zero=[],T=[(lab(l),cc) for l,cc in F['T']],S=[(lab(l),[v]) for l,v in S],sign=-1)
class Fam2(Fam):
    def __init__(s,c):
        old=forest.setE; forest.setE=lambda x:fam2(c)
        super().__init__('2'+c); forest.setE=old
if __name__=='__main__':
    f=Fam2('b'); print('nu',f.nu,'lines',f.L)
    A=UVel(f,(1,4)); D=IRel(f,(0,),(3,)); study(f,None,[()],'bare',faces=True) if False else None
    forest_mx=8
    for fo,l in (([()],'bare'),([(),(A,)],'UV'),([(),(A,),(D,),(A,D)],'UV+soft')):
        study(f,None,fo,l,rs=enumrays(fanpolys(f,fo),len(f.L),6))
    f=Fam2('a'); print('nu',f.nu,'lines',f.L); P_=UVel(f,(1,4,5)); Q_=UVel(f,(0,3,4))
    for fo,l in (([()],'bare'),([(),(P_,),(Q_,)],'UV')):
        study(f,None,fo,l,rs=enumrays(fanpolys(f,fo),len(f.L),5))
