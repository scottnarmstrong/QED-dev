"""Values at t = 32 from the expansion at infinity and Taylor polynomials on the seven panels. Writes sol.pkl."""
from system import *
from flint import fmpq_mat,arb,ctx
WP=760; ctx.prec=WP+80; ONE=1<<WP
AV=[4,5,6,7,8,9]; sc=[1,2,0,1,2,2]; K=330
P=fmpq_poly
def rser(n,d,K):   # t*n(t)/d(t) as Laurent series in u=1/t : list from order o
    dn=len(n)-1; dd=len(d)-1; a=P([fmpq(c) for c in reversed(n)]); b=P([fmpq(c) for c in reversed(d)])   # n=t^dn a(u), d=t^dd b(u)
    return dd-dn-1,a,b
def series_div(a,b,K):
    a=[a[i] for i in range(K)]; r=[]; b=[b[i] for i in range(len(b))]
    for i in range(K):
        v=a[i]
        for j in range(1,min(i,len(b)-1)+1): v-=b[j]*r[i-j]
        r.append(v/b[0])
    return r
def lead():
    D=DD; R=[[None]*6 for _ in range(6)]; r=[[fmpq(0)]*K for _ in range(6)]
    # stem=sqrt(1+4u)
    st=[fmpq(1)]
    for k in range(1,K+4): st.append(st[-1]*fmpq(4)*(fmpq(1,2)-(k-1))/k)
    for i,f in enumerate(AV):
        for (a,b),n in NN.items():
            if a!=f: continue
            o,x,y=rser(n,D,K); c=series_div(x,y,K+4)
            if b in AV:
                j=AV.index(b); o+=sc[j]-sc[i]; v=[fmpq(0)]*max(o,0)+c[max(-o,0):]; assert all(z==0 for z in c[:max(-o,0)]); R[i][j]=[-z for z in v[:K]]
            else:
                o-=sc[i]
                if b==1: c=mulser(c,st,K+4); o-=1
                else: assert b==0
                for q,z in enumerate(c):
                    if q+o<0: neg[i,q+o]=neg.get((i,q+o),0)+z
                    elif q+o<K: r[i][q+o]-=z
        for j in range(6):
            if R[i][j] is None: R[i][j]=[fmpq(0)]*K
        R[i][i][0]-=sc[i]
    return R,r
def mulser(a,b,n):
    c=P(a[:n])*P(b[:n]); return [c[i] for i in range(n)]
if __name__=='__main__':
    neg={}
    R,r=lead(); assert all(v==0 for v in neg.values()),neg
    kn={(0,0):1,(0,1):-1,(1,0):1,(2,0):1,(2,1):0,(3,0):fmpq(1,2),(3,1):fmpq(-1,2),(4,0):1,(5,0):fmpq(1,2),(5,1):fmpq(-4,3)}
    W=[]
    for k in range(K):
        v=[r[i][k]+sum((R[i][j][m]*W[k-m][j] for j in range(6) for m in range(1,k+1) if R[i][j][m]!=0),fmpq(0)) for i in range(6)]
        M=fmpq_mat([[ (fmpq(k) if i==j else fmpq(0))-R[i][j][0] for j in range(6)]+[v[i]] for i in range(6)])
        rows_=[[M[i,j] for j in range(7)] for i in range(6)]
        for (i,q),c in kn.items():
            if q==k: rows_.append([fmpq(1 if j==i else 0) for j in range(6)]+[fmpq(c)])
        E_,rk=fmpq_mat(rows_).rref(); assert rk==6 and all(E_[i,i]==1 for i in range(6)),(k,rk)
        W.append([E_[i,6] for i in range(6)])
        if k<4: print('order',k,W[-1],'rank without the leads',fmpq_mat([[M[i,j] for j in range(6)] for i in range(6)]).rank())
    T=32; u=arb(1)/T
    av=[sum(((arb(W[k][i])*u**(k+sc[i])) for k in range(K)),arb(0)) for i in range(6)]; print('last term 2^',float(abs(arb(W[K-1][0])*u**K).log()/arb(2).log()))
    disc=(arb(T)**2+4*T).sqrt(); ang=2*(arb(T).sqrt()/2).asinh(); arc=disc*ang
    y=[arb(1),disc,ang,arc]+av+[a*arc for a in av]
    fx=lambda a:int((a*ONE).mid().floor().unique_fmpz())
    y0=[fx(a) for a in y]+[0]*40

def step(A,H,l,c):
    r=[]
    for a in l: r.append(c+A*a); c=H*a
    return r+[c]
def shift(A,H,m,l):
    r=[]; n=0
    for c in reversed(l): r=step(A,H,r,c*m**n); n+=1
    return r
def system_at(A,H,m):
    """t=(A+H X)/m : D dY/dX = N Y with integer lists"""
    d=len(DD); D=[m*c for c in shift(A,H,m,DD)]; N={k:[H*m**(d-len(l))*c for c in shift(A,H,m,l)] for k,l in NN.items()}; g=0
    for f in [D]+list(N.values()):
        for c in f: g=math.gcd(g,c)
    return g,[c//g for c in D],{k:[c//g for c in f] for k,f in N.items()}
rd=lambda a,b:(2*a+b)//(2*b)
def taylor(D,N,y,n):
    Y=[[v] for v in y]; s=1 if D[0]>0 else -1
    for i in range(n-1):
        r=[0]*56
        for (a,b),c in N.items():
            yb=Y[b]; r[a]+=sum(c[m]*yb[i-m] for m in range(min(i,len(c)-1)+1) if c[m])
        for a in range(56):
            r[a]-=sum(D[m]*(i+1-m)*Y[a][i+1-m] for m in range(1,min(i,len(D)-1)+1)); Y[a].append(rd(s*r[a],s*D[0]*(i+1)))
    return Y
def horner(c,s):
    r=0
    for v in reversed(c): r=r*s+v
    return r
BR=[(20,32),(12,20),(fmpq(20,3),12),(4,fmpq(20,3)),(fmpq(8,3),4),(2,fmpq(8,3)),(fmpq(5,3),2)]
if __name__=='__main__':
    out=[]; y=y0; n=int(WP/1.585)+20
    for a,b in BR:
        a=fmpq(a);b=fmpq(b); c=(a+b)/2; r_=(b-a)/2; m=math.lcm(int(c.q),int(r_.q),int(b.q)); A=int((c*m).p); H=int((r_*m).p)
        _,D,N=system_at(A+H,H,m); mid=[horner(c_,-1) for c_ in taylor(D,N,y,n)]   # expansion about b with the same radius
        _,D,N=system_at(A,H,m); Y=taylor(D,N,mid,n); chk=max(abs(horner(q_,1)-v) for q_,v in zip(Y,y)); y=[horner(q_,-1) for q_ in Y]
        print(f'panel [{a},{b}] back at the right end 2^{chk.bit_length()-WP}  size {max(abs(v) for f in Y for v in f).bit_length()-WP}  coefficient 200: 2^{max(abs(f[200]) for f in Y).bit_length()-WP}',flush=True)
        out.append(dict(a=str(a),b=str(b),A=A,H=H,m=m,P=Y))
    e=lambda i:float(arb(y[i])/ONE); print('at 5/3',[e(i) for i in range(16)])
    pickle.dump(dict(WP=WP,y0=y0,panels=out,Y=y),open('sol.pkl','wb'))
