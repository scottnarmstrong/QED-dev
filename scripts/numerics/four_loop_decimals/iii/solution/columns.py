"""The approximate solution and the 25 columns on all discs, as polynomials with integer coefficients, and the weights on the two paths.
Writes columns.pkl and weights.pkl; the errors that are printed are floating point estimates. usage: columns.py p pc size  (bits of the vector, relative bits of the columns, bits of the weights)"""
import sys; A_=[int(x) for x in sys.argv[1:5]]; sys.argv=['x','420','900']; from fractions import Fraction as Fr
from integral import *; import cpan, time
from cpan import *
p0,pc,ws=A_[:3]; t0=time.time(); say=lambda *a: print('%4.0fs'%(time.time()-t0),*a,flush=True)
F_=[[0,1],[-1,1],[-2,1],[-4,1],[-16,1]]
def row(i):
    den=[[D['ak'][i]]]+[f for f,k in zip(F_,D['ae'][i]) for _ in range(k)]; ent=[(j,list(l)) for j,l in enumerate(D['am'][i]) if l]
    x=max([len(l)-1 for _,l in ent]+[0])-cpan.deg(den); return den+([[1]+[0]*x] if x>0 else []),ent
S0=[row(i) for i in range(n)]; SK=S0+[([[3],[0,1],[0,1],[-4,1]],[(0,[-8,-2,1]),(n,[0,-6])])]
# lattice basis at 4 (exact), coordinates of the solution
T6=pickle.load(open(STORE+'lat4.pkl','rb'))['E6']; T6=fmpq_mat(25,25,[fmpq(*map(int,(x.split('/')+['1'])[:2])) for r in T6 for x in r])
a=arb_mat([[arb(x[0])] for x in C['a']]); th=mid(toarb(T6).inv()*a); c_=[int((th[i,0]*arb(2)**p0).mid().floor().unique_fmpz()) for i in range(25)]
B=ext(an(4)[0]); L=toarb(T6); af=arb_mat([[sum((arb(T6[i,j])*c_[j] for j in range(25)),arb(0))/arb(2)**p0] for i in range(25)])
X=arb_mat([[L[i,j] for j in range(25)]+[af[i,0]] for i in range(25)])   # 25 columns and the vector, in the coordinates of B
def geo(c,r):
    c=Fr(c); r=Fr(r); m=math.lcm(c.denominator,r.denominator); return (int(c*m),0),(int(r*m),0),m
def coefs_(c,r,V,at,Kat,nK):
    """Coefficients (functions x columns x orders) of z^k, from the values V at the point at; V at the other end."""
    q=fmpq(Fr(c).numerator,Fr(c).denominator); rr=fmpq(Fr(r).numerator,Fr(r).denominator); nc=V.ncols()
    P_=mid(frame(q,at,0,K,0,True).inv()*V) if q!=16 else mid(hstack(frame(16,at,0,K,0,True),frame(16,at,fmpq(1,2),K,0,True,False)).inv()*V)
    return P_
def polys(c,r,P_,bits,K0=None,at=None):
    """list over columns of list over functions of arb coefficients of z^k; K from its equation, constant from K0 at z=at."""
    q=fmpq(Fr(c).numerator,Fr(c).denominator); rr=fmpq(Fr(r).numerator,Fr(r).denominator); Y,Gm,N0,_=series(q,K,0,0); nc=P_.ncols()
    top=arb_mat([[P_[i,j] for j in range(nc)] for i in range(N0)]); cf=[]; pw=arb(1)
    for k in range(K):
        out=[]
        for M,rw in ((Gm,1),(Y,N)):
            m=M.get(k,{}).get(0)
            if m is None: z=arb_mat(rw,nc)
            else:
                m=toarb(m) if isinstance(m,fmpq_mat) else m; z=m*arb_mat([[top[i,j] for j in range(nc)] for i in range(m.ncols())])
            if rw==1 and k==0: z=z+arb_mat([[P_[N0,j] for j in range(nc)]])
            out+=(z*pw).tolist()
        cf.append([[x.mid() for x in rw_] for rw_ in out]); pw*=arb(rr)
    # K: 3 T^2 (T-4) K'/r = (T+2)(T-4) G - 6 T K with T = c + r z
    def pm(a,b):
        s=[fmpq(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): s[i+j]+=x*y
        return s
    A=[3*x/rr for x in pm(pm([q,rr],[q,rr]),[q-4,rr])]; Bg=pm([q+2,rr],[q-4,rr]); Bk=[6*q,6*rr]; fa=[arb(x) for x in A]; fg=[arb(x) for x in Bg]; fk=[arb(x) for x in Bk]
    Ks=[]
    for j in range(nc):
        g=[cf[k][0][j] for k in range(K)]
        def ser(k0,src):
            s=[k0] if A[0]!=0 else []
            for m in range(K-1 if A[0]!=0 else K):
                z=arb(0)
                if src:
                    for i,x in enumerate(fg):
                        if m>=i: z+=x*g[m-i]
                for i,x in enumerate(fk):
                    if m>=i and m-i<len(s): z-=x*s[m-i]
                for i,x in enumerate(fa):
                    if (i if A[0]!=0 else i>=2) and m-i+1>=0: z-=x*(m-i+1)*s[m-i+1]
                s.append((z/(fa[0]*(m+1) if A[0]!=0 else fa[1]*m+fk[0])).mid())
            return s
        val=lambda s,t: sum((x*arb(t)**i for i,x in enumerate(s)),arb(0))
        if A[0]==0: s=ser(None,True)
        else:
            u=ser(arb(0),True); h=ser(arb(1),False); b=((K0[j]-val(u,at))/val(h,at)).mid(); s=[(x+b*y).mid() for x,y in zip(u,h)]
        Ks.append(s)
    return [[[cf[k][i][j] for k in range(K)] for i in range(n)]+[Ks[j]] for j in range(nc)]
def rnd_(cols,ps):
    """integers, cut where the coefficients are below 1/2"""
    out=[]
    for f,p in zip(cols,ps):
        s=[]
        for v in f:
            x=[int((y*arb(2)**p+arb(1)/2).mid().floor().unique_fmpz()) for y in v]
            while x and x[-1]==0: x.pop()
            s.append(x)
        out.append(s)
    return out
def rest(sys,al,et,m,sol,skip=()):
    E=[]; k=0; t=abs(al[0])+abs(et[0])
    for i,(den,ent) in enumerate(sys):
        if not sol[i] and not any(sol[j] for j,_ in ent): E.append(0); continue
        Ec=[1]; r=lambda f,d: [x[0] for x in coefs(al,et,m,f,d)]; d=cpan.deg(den)
        for f in den: Ec=conv(Ec,r(f,len(f)-1))
        R=[m*x for x in conv(Ec,[q*c for q,c in enumerate(sol[i])][1:] or [0])]
        for j,l in ent:
            q=conv([et[0]*x for x in r(l,d)],sol[j]); R+=[0]*(len(q)-len(R))
            for i1,x in enumerate(q): R[i1]-=x
        while R and R[-1]==0: R.pop()
        E.append(max([abs(x) for x in R] or [0])); k=max(k,len(R))
    return E,k
def leg_(sys,al,et,m,leg,sl,wt,Es,p):
    """growth (natural logarithm) and largest residual rho 2^p of a leg for each column"""
    la,lb,q=leg; a1,b1,m1=along(al,et,m,leg); G=0; rh=[Fr(0)]*len(Es)
    for rows in sizes(sys,a1,b1,m1,sl,len(sys)):
        g=0
        for i,(lo,A,d,e) in enumerate(rows):
            g=max(g,upper(b1)*sum(u*wt[j] for j,u in e)*A/(4*wt[i]*sl*m1*lo))
            f=Fr(upper(lb)*A*(sl*q)**d,wt[i]*m1*lo)
            for c,(E,k) in enumerate(Es): rh[c]=max(rh[c],f*k*E[i])
        G+=2*g
    return G,rh
real=[((0,0),(1,0),1)]; neg=[((0,0),(-1,0),1)]; ray=[((3,0),(1,0),8),((3,0),(1,0),4)]; ren=[((-a[0],0),(-b[0],0),q) for a,b,q in ray]
rarc=[((-a[0],a[1]),(-b[0],b[1]),q) for a,b,q in arc()]
up=[(4,Fr(7,4),ray,8),(Fr(59,8),Fr(13,8),real,8),(16,7,arc(),8),(Fr(63,2),Fr(17,2),real,12)]; down=[(4,Fr(7,4),ren,8),(Fr(31,16),Fr(5,16),neg,8),(1,Fr(5,8),rarc,8)]
lgb=lambda x: float((abs(x.mid())+arb(2)**-2000).log().mid())/math.log(2)
REL={}; SOL={}
def rel1():
    "the two rows of the parameters at 1 that vanish on analytic solutions"
    Y1,G1,P1,_=local(1,5,Kex=5); rows=[]
    for M in (Y1,G1):
        for k,y in M.items():
            for a,m in y.items():
                if a or k<0: rows+=[r+[fmpq(0)] for r in rowsof(m)]
    E,rk=fmpq_mat(len(rows),P1+1,[x for r in rows for x in r]).rref(); return toarb(fmpq_mat(rk,P1+1,[E[i,j] for i in range(rk) for j in range(P1+1)]))
def fq(x,d):
    "upper bound of |x| 2^d as a fraction"
    y=abs(x.mid())*arb(2)**d; k=60 if y>arb(2)**-50 else 400; return Fr(int((y*arb(2)**k).mid().floor().unique_fmpz())+1,2**k)
if __name__=='__main__':
    lg=lambda x: (math.log2(x) if isinstance(x,(int,float)) else math.log2(x.numerator)-math.log2(x.denominator)) if x>0 else -9999
    P4=mid(toarb(B)*X); C4=polys(4,Fr(7,4),P4,p0)
    # sizes of the columns: scale so that the largest coefficient of F at 4 has pc bits
    top=[max(float(abs(x).log().mid())/math.log(2) if x!=0 else -9e9 for f in c for x in f) for c in C4]; ps=[math.ceil(pc-t) for t in top[:25]]+[p0]; say('largest coefficients of the lattice columns, bits',[round(t) for t in top],'scales',ps)
    ps=[max(0,x) for x in ps]
    ev1=lambda cols,z: [[sum((x if (z==1 or i%2==0) else -x for i,x in enumerate(f)),arb(0)) for f in c] for c in cols]
    m16=mat(C['m16'])*X; m1=mat(C['m1'])*X
    res={}
    for name,path,nf in (('up',up,51),('down',down,50)):
        sy=(SK if nf==51 else S0); segs=[along(*geo(c,r),l)+(s,) for c,r,L,s in path for l in L]; W,inf=pathWeights(sy,segs,size=ws,info=True); say(name,'growth %.0f weights %.0f f %.2f'%inf[1:4])
        e=[Fr(1)]*26; V=None; cur=X  # start error at z = +-1/4: 1 unit (tested in CentreKernel.lean)
        for nr,(c,r,L_,s) in enumerate(path):
            al,et,m=geo(c,r); q=fmpq(Fr(c).numerator,Fr(c).denominator); sg=1 if name=='up' else -1
            if c==4: cols=C4
            else:
                at=fmpq(-Fr(r).numerator*sg,Fr(r).denominator); Vm=arb_mat([[V[j][i] for j in range(26)] for i in range(n)])
                if c in (16,1):  # relation(s): only the component(s) with the largest |m_i| w_i are changed
                    if c==16: H_=hstack(frame(16,at,0,K,0,True),frame(16,at,fmpq(1,2),K,0,True,False)).inv(); mr=[[H_[n-1,i].mid() for i in range(n)]]
                    else: mr=[[x.mid() for x in r_] for r_ in (rel1()*frame(1,at,0,K,0).inv()).tolist()]
                    pv=[]
                    for k in range(len(mr)):
                        i0=max((i for i in range(1,n) if i not in pv),key=lambda i: lgb(mr[k][i])+math.log2(W[i])); pv.append(i0); x=mr[k][i0]; mr[k]=[(y/x).mid() for y in mr[k]]
                        for h in range(len(mr)):
                            if h!=k: x=mr[h][i0]; mr[h]=[(y-x*z).mid() for y,z in zip(mr[h],mr[k])]
                    fac=1+sum(sum(float(abs(mr[k][i]))*W[i] for i in range(n))/W[pv[k]] for k in range(len(mr)))
                    ch=[[sum((mr[k][i]*Vm[i,j] for i in range(n)),arb(0)).mid() for j in range(26)] for k in range(len(mr))]
                    say('relations at',c,'functions',pv,'loss 2^%.1f'%math.log2(fac),'largest relative change 2^',[max(round(lgb(ch[k][j])-max(lgb(Vm[i,j]) for i in range(n))) for k in range(len(mr))) for j in range(26)])
                    for k in range(len(mr)):
                        sm=Fr(sum(float(abs(mr[k][i]))*W[i] for i in range(n))).limit_denominator(1000)+1
                        REL[c,k]=([x.str(60,radius=False) for x in ch[k]],[str(sm*x) for x in e],[max((float(abs(Vm[i,j]))/W[i] for i in range(n))) for j in range(26)],pv[k])
                    for k,i0 in enumerate(pv):
                        for j in range(26): Vm[i0,j]=(Vm[i0,j]-ch[k][j]).mid()
                    e=[x*Fr(fac).limit_denominator(1000)+x/500 for x in e]
                P_=coefs_(c,r,Vm,at,None,None); K0=[V[j][n] for j in range(26)]
                cols=polys(c,r,P_,p0,K0,-sg)
            sol=rnd_(cols,ps); SOL[c if name=='up' or c!=4 else '4down']=dict(al=al,et=et,m=m,sol=sol,path=L_,s=s,W=W,name=name,e0=[str(x) for x in e]); Es=[rest(sy,al,et,m,s_) for s_ in sol]
            if c==4: say('low orders of the residuals',max(abs(x) for s_ in sol for x in [0]))
            size=sum(x.bit_length() for s_ in sol for f in s_[:nf] for x in f)/8e6; j_err=[Fr(1,2)*max(map(len,s_)) for s_ in sol]
            lr=[]
            for l in L_:
                g,rh=leg_(sy,al,et,m,l,s,W,Es,p0); lr.append(g); ex=Fr(math.exp(g)).limit_denominator(10**6)+1
                e=[ex*(x+2*y) for x,y in zip(e,rh)]
            mn=min(W); e=[x+Fr(h)/mn for x,h in zip(e,j_err)]
            V=ev1(cols,sg); say(name,'disc',c,'MB (binary) %.2f'%size,'vector %.2f'%(sum(x.bit_length() for f in sol[25][:nf] for x in f)/8e6),'growth 2^',[round(g/math.log(2),1) for g in lr],'errors (units 2^-p) 2^',[round(lg(x)) for x in e])
        res[name]=(W,e,V)
    pickle.dump(dict(ps=ps,discs=SOL),open(STORE+'columns.pkl','wb'))
    pickle.dump({k:W for k,(W,e,V) in res.items()},open(STORE+'weights.pkl','wb'))
