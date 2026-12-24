import pickle,sys,itertools,random,time
from rb2 import *; import ser
from ser import *
c=pickle.load(open('rb_f2b_t.pkl','rb'))
def ext(p,d1=0): return {k+(d1,0):v for k,v in p.items()}
def tadd(*a):
    r={}
    for p,s in a:
        for k,v in p.items(): r[k]=r.get(k,0)+s*v
    return {k:v for k,v in r.items() if v}
sel=lambda p,f:{k:v for k,v in p.items() if f(k)}
rho=pa(pa(mono(2,x1=1),mono(1,x1=2)),mono(-1,x1=3))
top=sel(c,lambda k:k[0]==1); assert max(k[0] for k in c)==1
M={}
for ij in {k[4:] for k in top}:
    a=top.get((1,0,0,0)+ij,0); b=top.get((1,1,0,0)+ij,0); add(M,(0,0,0,0)+ij,(a+Q(2,3)*b)/3)
Aos=pa(top,pm(rho,M))
lo=lambda p:sel(p,lambda k:2*k[4]+k[5]<=1)
def shiftD3(p): return {(k[0],k[1],k[2],k[3],k[4],k[5]+1,k[6]+1,k[7]):v for k,v in p.items()}   # multiply by delta1*D3
def C2(p,keep):   # two-order expansion along C; keep=True if b contains delta1
    q=lo(p); r=ext(q)
    if keep: r=tadd((r,1),(shiftD3(ext(sel(q,lambda k:k[4:]==(0,0)))),-1))
    return r
m1=pa(pa(mono(2,w1=1),mono(2,x1=1)),mono(-1,x1=2))     # on-shell label (1,1), parent (1,2)
x1b=pa(pa(ONE,mono(-2,x1=1)),mono(1,x1=2))
E0=pa(ps(pa(pm(x1b,D3),m1),-256),ps(D3,-128)); EA=ps(m1,-256)
def uvP(p,n,keep,cnt=lambda k:k[0]+k[2]+k[4]):
    """leading (log) coefficient under all alphas -> 0: total degree n in w and r, exponent complete"""
    pn=num(p); G={}
    for k,cc in pn.items():
        for (q,y),c2 in outer(k[4],k[5]).items(): z=k[:4]+(q,y); G[z]=(G.get(z,0)+cc*c2)%P
    G={k:v for k,v in G.items() if v}; hi=max(map(cnt,G)); assert hi<=n,(hi,n); G={k:v for k,v in G.items() if cnt(k)==n}
    def f(R):
        rp,yp,ph,_=R.outerdata(keep); tot=ZERO
        for k,v in G.items():
            t=rp[k[4]]*yp[k[5]]*R.pw[0][k[0]]*R.pw[1][k[1]]
            if R.nb>1: t=t*R.pw[2][k[2]]*R.pw[3][k[3]]
            tot=tot+t.scale(v)
        tot=tot*rp[2]
        for W in R.w: tot=tot*W*W
        return tot,ph
    return f
F=(0,); N=()
T=[('bare',1,num(ext(c)),F),('A',-1,num(ext(Aos)),N),('P',-1,uvP(c,3,F),F),('PA',1,uvP(top,3,N),N),('PAm',1,uvP(pm(rho,M),2,N,lambda k:k[4]),N),
   ('E',-1,num(ext(E0)),F),('AE',1,num(ext(EA)),N),
   ('C2',-1,num(C2(c,True)),N),('AC2',1,num(C2(Aos,False)),N),
   ('EC2',1,num(C2(E0,True)),N),('AEC2',-1,num(C2(EA,False)),N)]
nu={0:1,1:1,3:3,4:2}; L=(0,1,3,4)
def scan(T,lab,rng=range(-5,3),show_=8,rawb=False):
    t=time.time(); rg=random.Random(3); al={l:rg.randrange(1,P) for l in L}; mn=99; bad=[]; n=0; hist={}
    for v in itertools.product(rng,repeat=4):
        if not any(v): continue
        w=dict(zip(L,v)); os_=phis(T,w,al,1)
        if not (0 in os_ or (min(os_)>=1 and all(x==1 for x in v))): continue
        n+=1; b,rw=order(T,w,al,1,nu); mn=min(mn,b); hist[b if b<99 else 99]=hist.get(b if b<99 else 99,0)+1
        if b<=0: bad.append((v,b,rw))
    print(lab,'vectors',n,'min margin',mn,'nonpositive',len(bad),bad[:show_],round(time.time()-t),'s',flush=True)
if __name__=='__main__':
    print('M outer log part',{k:v for k,v in M.items()})
    scan(T,'all, undamped',range(-6,4)); scan(T[:5]+T[7:9],'no E',range(-4,2)); scan(T[:7],'no C2',range(-4,2))
