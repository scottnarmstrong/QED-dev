"""Chooses the grid for N decimals (floating point; the decision is made by budgetCheck in the kernel).
Cost model: CN ms per node, CS ms per shape.

usage: choose_grid.py N... Writes gridN.json and gridN.txt in the current directory. No Lean file."""
import sys,json,os
from math import *
CN,CS,CR=33.,60.,300.               # ms per node, shape, row (one r in one cell); only used to weigh them against each other
W=1.51;SC=6e13;CC=2e16;LC=1.5e17;EC=1e19;LOW=1872365.;HIGH=518096128.;RF=1.78885;SHARE=.6
def panels(x):
    if x>=log(4)+1e-9:return [-1]
    d=max(0,ceil((log(1.25)-x)/log(5)+1e-9));return list(range(d))+[100+d]
def den(l,full):return 1-exp(-l/2 if full else -l)   # 1 - 1/rho; on the full interval the order is 2 n, so l = 2 log rho
def g(lr,n,full=False):return 4*exp(-2*n*lr)/den(lr,full)
def build(N,H,K,J,wB,wT,B0=6):
    """scales grouped by cut and panels; returns groups {(B,p,t):[ks]} and error weights"""
    h=H/1e6;G={};core={};long={}
    for k in range(-K,J+1):
        x=k*h
        if x<0:B=0
        elif x<=B0:B=B0
        else:B=B0+wB*ceil((x-B0)/wB-1e-12)
        if B<x:return None
        L=(1+max(0,x))**2;a=exp(-B)
        core[B]=core.get(B,0)+h*a*CC*L
        if B:long[B]=long.get(B,0)+h*B*LC*L*exp(-x)
        w=h*(a+B*exp(-x)/2)*EC*L*min(1,exp(x))**4
        for p in panels(x):
            t=0 if x>=0 else ceil(-x/wT)
            q=G.setdefault((B,p,t),[[],0.]);q[0].append(k)
            q[1]+=w*(1 if p==-1 else (1 if p>=100 else .8)*125.**-(p%100))
    return h,G,core,long
def solve(N,H,K,J,wB,wT,B0=6):
    b=build(N,H,K,J,wB,wT,B0)
    if b is None:return None
    h,G,core,long=b;X=h*J;Y=h*K;u=1+X
    fixed=21*SC/expm1(2*pi*W/h)+HIGH*exp(-2*X)*(u**3/2+.75*u*u+.75*u+.375)+LOW*exp(-5*Y)/5
    rest=SHARE*.97*10.**-N-fixed
    if rest<=0:return None
    lp=lambda p:2*log(RF) if p==-1 else log(2.)
    ll={B:asinh(2*W/B) for B in long};l0=log(2.25)
    def at(lam):
        c0={B:60 for B in core};c1={B:90 for B in long};n={}
        def best(E,l,cost,full=False): # smallest order with marginal error below lam*cost
            A=E*4/den(l,full)
            v=log(max(A*(1-exp(-2*l))/(lam*cost),1e-300))/(2*l);return max(1,ceil(v))
        for _ in range(30):
            n2={}
            for (B,p,t),(ks,E) in G.items():
                n2[B,p,t]=best(E,lp(p),(c0[B]+c1.get(B,0))*(len(ks)*CN+CS),p==-1)
            unit={B:sum(n2[q]*(len(G[q][0])*CN+CS)+CR for q in G if q[0]==B) for B in core}
            d0={B:best(core[B],l0,unit[B]) for B in core};d1={B:best(long[B],ll[B],unit[B]) for B in long}
            if d0==c0 and d1==c1 and n2==n:break
            c0,c1,n=d0,d1,n2
        err=sum(E*g(lp(q[1]),n[q],q[1]==-1) for q,(ks,E) in G.items())+sum(core[B]*g(l0,c0[B]) for B in core)+sum(long[B]*g(ll[B],c1[B]) for B in long)
        return err,c0,c1,n
    lo,hi=-150.,20.
    for _ in range(45):
        mid=(lo+hi)/2
        if at(exp(mid))[0]<=rest:lo=mid
        else:hi=mid
    err,c0,c1,n=at(exp(lo))
    nodes=sum((c0[B]+c1.get(B,0))*n[B,p,t]*len(G[B,p,t][0]) for B,p,t in G);shapes=sum((c0[B]+c1.get(B,0))*n[B,p,t] for B,p,t in G)
    rows=sum(c0[B]+c1.get(B,0) for B,p,t in G)
    return nodes*CN+shapes*CS+rows*CR,nodes,shapes,(err+fixed)*10**N,H,K,J,wB,wT,B0,c0,c1,n,G
def tails(N,h,part):
    J=1;
    while True:
        X=h*J;u=1+X
        if X>=.5 and HIGH*exp(-2*X)*(u**3/2+.75*u*u+.75*u+.375)<=part*10.**-N:break
        J+=1
    K=ceil(log(LOW/5/(part/20*10.**-N))/5/h);return K,J
def choose(N):
    best=None;cs=[]
    h0=2*pi*W/(log(21*SC/.05)+N*log(10))
    for f in (.98,1.,1.015,1.025):
        for part in (.1,.2,.3):
            H=int(h0*f*1e6);K,J=tails(N,H/1e6,part)
            if f!=1. and part!=.2:continue
            for wB in (2,3,4,5,6,8):
                for wT in (1.5,2,3,4,6):
                    for B0 in (6,7,8,10):
                        s=solve(N,H,K,J,wB,wT,B0)
                        if s and (best is None or s[0]<best[0]):best=s
    H0,K,J,wB,wT,B0=best[4:10]
    for H in range(int(H0*.985),int(H0*1.02),max(1,H0//400)):
        for part in (.05,.08,.12,.16,.2,.25,.3,.35,.4):
            K,J=tails(N,H/1e6,part)
            for dK in (0,1):
                s=solve(N,H,K+dK,J,wB,wT,B0)
                if s and s[0]<best[0]:best=s
    return best
def data(N,s):
    cost,nodes,shapes,err,H,K,J,wB,wT,B0,c0,c1,n,G=s;at={}
    for (B,p,t),(ks,E) in G.items():
        for k in ks:at.setdefault(k,(B,c0[B],c1.get(B,0),[]))[3].append((p,n[B,p,t]))
    runs=[]
    for k in range(-K,J+1):
        B,a,b,ps=at[k];r=[B,a,b,[list(z) for z in sorted(ps)]]
        if runs and runs[-1][1]==r:runs[-1][0]+=1
        else:runs.append([1,r])
    cells=[dict(cut=B,core=c0[B],long=c1.get(B,0),panel=('full' if p==-1 else 'last %d'%(p-100) if p>=100 else 'step %d'%p),order=n[B,p,t],first=min(ks),count=len(ks)) for (B,p,t),(ks,E) in sorted(G.items())]
    assert all(c['count']==len(range(c['first'],c['first']+c['count'])) for c in cells)
    rows=sum(c['core']+c['long'] for c in cells);pieces=sum(1+(c['long']>0) for c in cells)
    orders=sorted({x for _,(B,a,b,ps) in runs for x in [a,b]+[(2*m if p==-1 else m) for p,m in ps]}-{0})
    return dict(N=N,step=[H,10**6],left=K,right=J,cut=[B0,wB,wT],nodes=nodes,shapes=shapes,rows=rows,pieces=pieces,cells=cells,errorTimes10N=err,runs=runs,orders=orders)
def lean(D,name):
    f=lambda p,n:'(.full, %d)'%n if p==-1 else '(.last %d, %d)'%(p-100,n) if p>=100 else '(.step %d, %d)'%(p,n)
    r=',\n  '.join('(%d, ⟨%d, %d, %d, [%s]⟩)'%(c,B,a,b,', '.join(f(*q) for q in ps)) for c,(B,a,b,ps) in D['runs'])
    return 'def %s : Grid := NodeGrid.gridOf (%d / 1000000) %d %d [\n  %s]\n'%(name,D['step'][0],D['left'],D['right'],r)
if __name__=='__main__':
    d=''
    for N in map(int,sys.argv[1:]):
        D=data(N,choose(N));json.dump(D,open(d+'grid%d.json'%N,'w'));open(d+'grid%d.txt'%N,'w').write(lean(D,'grid%d'%N))
        print(N,'h',D['step'][0],'K',D['left'],'J',D['right'],'cut',D['cut'],'nodes',D['nodes'],'shapes',D['shapes'],'rows',D['rows'],'pieces',D['pieces'],'err %.3f'%D['errorTimes10N'],'runs',len(D['runs']),'orders',len(D['orders']),'max',D['orders'][-1],'pairs',sum((o+1)//2 for o in D['orders']),flush=True)
