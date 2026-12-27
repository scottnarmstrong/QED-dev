"""The rows as integer polynomials, with the test in exact arithmetic. usage: inner_rows.py end S kappa M mu bits"""
from inner import *
from place import STORE
def build1(end,S,kappa,M,mu,bits):
    rows,h=system1(end); n=49; k0,w=weights(rows,[0]*n,S,float(kappa)); R=residue(rows); print(end,'radius',round(k0,3),'weights to 2^%.1f'%(math.log2(max(w))-WS))
    Rt=R.transpose(); X=R-fmpq_mat(n,n,[fmpq(h,2) if i==j else fmpq(0) for i in range(n) for j in range(n)])
    if h: # left eigenvector
        B,rk=X.transpose().rref(); free=[j for j in range(n) if not any(B[i,j]!=0 and all(B[i,l]==0 for l in range(j)) for i in range(rk))]; assert len(free)==1
        v=[fmpq(0)]*n; v[free[0]]=fmpq(1)
        for i in range(rk):
            p=next(j for j in range(n) if B[i,j]!=0); v[p]=-B[i,free[0]]
        fs=[v]
    else:
        B,rk=R.rref(); fs=[[B[i,j] for j in range(n)] for i in range(rk)]
    out=[]
    # series of A
    ser=[[None]*n for _ in range(n)]
    K=M+1
    from flint import fmpq_series
    ctx.cap=K
    A=[fmpq_mat(n,n) for _ in range(K)]
    for i,(d,e) in enumerate(rows):
        di=fmpq_series(d,K).inv() if hasattr(fmpq_series,'inv') else 1/fmpq_series(d,K)
        for l,x in e.items():
            s=di*fmpq_series(x,K); 
            for k in range(K): 
                if s[k]!=0: A[k][i,l]=s[k]
    ctx.prec=bits+300; Ab=[arb_mat(a) for a in A]; I=fmpq_mat(n,n,[fmpq(1) if i==j else fmpq(0) for i in range(n) for j in range(n)])
    for f in fs:
        den=1
        for x in f: den=den*int(x.q)//math.gcd(den,int(x.q))
        q=[fmpq_mat(1,n,[x*den for x in f])]
        for m in range(1,mu):
            r=fmpq_mat(1,n)
            for k in range(1,m+1): r+=q[m-k]*A[k]
            q.append(-r*(I*(fmpq(m)-fmpq(h,2))+R).inv())
        Dl=1
        for y in q:
            for j in range(n): Dl=Dl*int(y[0,j].q)//math.gcd(Dl,int(y[0,j].q))
        qb=[arb_mat(y) for y in q]
        for m in range(mu,M+1):
            r=arb_mat(1,n)
            for k in range(1,m+1): r+=qb[m-k]*Ab[k]
            qb.append(-r*(arb_mat(I*(fmpq(m)-fmpq(h,2))+R)).inv())
        ex=max(0,bits+20-Dl.bit_length()); Dl<<=ex; Q=[[0]*(M+1) for _ in range(n)]
        for i in range(n):
            g=1<<max(0,Dl.bit_length()-(bits+(w[i].bit_length()-WS)+8))
            for m in range(M+1):
                if m<mu: y=q[m][0,i]*Dl; assert y.q==1; Q[i][m]=int(y.p)
                else: Q[i][m]=int((qb[m][0,i]*arb(fmpz(Dl))/g+arb(0.5)).mid().floor().unique_fmpz())*g
            while Q[i] and Q[i][-1]==0: Q[i].pop()
        out.append((Dl,Q))
    E=fmpz_poly([1])
    for d,_ in rows: d=fmpz_poly(d); g=E.gcd(d); E*=d//g
    if E(0)<0: E=-E
    cof=[[int(c) for c in (E//fmpz_poly(d)).coeffs()] for d,_ in rows]; E=[int(c)<<12 for c in E.coeffs()]; cof=[[x<<12 for x in c] for c in cof]; de=len(E)
    v=math.floor(min(Fraction(lowL(homL(2*t+1,2*S,E,de)),(2*S)**de) for t in range(S))); assert v>0
    return dict(end=end,rows=rows,h=h,w=w,E=E,cof=cof,v=v,mu=mu,kappa=kappa,S=S,n=n,q=out)
def check1(B):
    n,h,E,mu=B['n'],B['h'],B['E'],B['mu']; col=[{} for _ in range(n)]; B['e']=[]
    for i,(d,e) in enumerate(B['rows']):
        for l,x in e.items(): col[l][i]=lmul(B['cof'][i],x)
    for Dl,Q in B['q']:
        err=Fraction(0); es=[]; tot=0
        for l in range(n):
            r=[0]*(len(E)+max(map(len,Q))+20)
            for i,x in enumerate(Q[l]):
                for j,y in enumerate(E): r[i+j]+=(2*i-h)*x*y
            for i,x in col[l].items():
                for a,s in enumerate(x):
                    if s:
                        for b,t in enumerate(Q[i]): r[a+b]+=2*s*t
            assert not any(r[:mu]),(l,[k for k in range(mu) if r[k]]); m=max(map(abs,r)); es.append(m.bit_length()); num=sum(1 for x in r if x)
            err+=Fraction(num*m*B['w'][l],Dl*B['v'])/2**WS; tot+=sum((a*b)/3.32+8 for a,b,t in stair(Q[l]))
        B['e'].append(es); print('  row: error 2^%.1f'%math.log2(err),'Delta 2^%d'%Dl.bit_length(),'length',max(len(q) for q in Q),'MB %.4f'%(tot/1e6))
if __name__=='__main__':
    a=sys.argv; B=build1(a[1],int(a[2]),int(a[3]),int(a[4]),int(a[5]),int(a[6])); check1(B)
    pickle.dump(B,open(STORE+f'cert_{a[1]}.pkl','wb'))
