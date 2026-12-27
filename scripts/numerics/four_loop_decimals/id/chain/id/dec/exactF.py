"""Exact reduction of the sums of the words and of the system to the basis (exactF)."""
import sys,os,store,json,time; sys.dont_write_bytecode=True
A='@W@/id/ibp3'; os.chdir(A); sys.path.insert(0,A)
from reduce import *
B='@W@/id/dec/'; t0=time.time()
M={L:Model(L) for L in (1,2,3)}
class Fr2:
    __slots__=('n','m')
    def __init__(s_,n,m=None):
        m=one if m is None else m; n=n if not isinstance(n,int) else one*n
        g=n.gcd(m) if n else m; s_.n=n//g; s_.m=m//g
        if s_.m.leading_coefficient()<0: s_.n=-s_.n; s_.m=-s_.m
    def __add__(a,b): return Fr2(a.n*b.m+b.n*a.m,a.m*b.m) if b.n else a
    def __neg__(a): return Fr2(-a.n,a.m)
    def __mul__(a,b): return Fr2(a.n*b.n,a.m*b.m)
    def inv(a): return Fr2(a.m,a.n)
    def ds(a): return Fr2(a.n.derivative(1)*a.m-a.n*a.m.derivative(1),a.m*a.m)
F=Fr2; z0=F(one*0); u1=F(one)
def lin(*t):
    o={}
    for c,v in t:
        for i,x in v.items():
            y=o.get(i,z0)+c*x
            if y.n: o[i]=y
            else: o.pop(i,None)
    return o
DE={}; TR={}
for L,f in ((1,'de1.json'),(2,'de2.json'),(3,'de3a.json')):
    a,b=store.load(open(f,'r')); r,h=load(a); TR[L]={(L,)+i:F(x,h if not isinstance(h,int) else one*h) for i,x in r.items()}
    for i,x in b.items(): r,h=load(x); DE[(L,)+i]={(L,)+j:F(y,h*s*2 if not isinstance(h,int) else one*h*s*2) for j,y in r.items()}
def D_(v): return lin((u1,{i:x.ds() for i,x in v.items()}),*[(x,DE[i]) for i,x in v.items()])
S=F(s); e=F(4-d,one*2); q=lambda a,b=1:F(one*a,one*b)
def th(v): return lin((S,D_(v)))
T=(e*(e+q(-1))).inv()
def pw(a,n):
    r=u1
    for _ in range(n): r=r*a
    return r
DL={L:lin((pw(T,L)*q((-1)**(L-1),4**(L-1)*3)*S.inv(),TR[L])) for L in (1,2,3)}
U=lambda L,v: lin((q(-2)*q(L)*e,v),(q(-2),th(v)))
Z1=-(q(3)+q(-2)*e)*(q(4)*e*(u1+q(-2)*e)).inv(); Z2p=q(9,32)*(e*e).inv()+q(45,64)*e.inv()
N1=U(1,DL[1]); N2=lin((q(1,2),U(1,N1)),(q(-1,2),N1))
f=lin((u1,DL[3]),(Z1,U(2,DL[2])),(Z1*Z1,N2),(Z2p,N1))
W=[D_(D_(lin((q(8)*S,x)))) for x in (f,N1)]
print('%.0fs'%(time.time()-t0),'entries of W in the masters',len(W[0]),flush=True)
def dn(i): return str(i[0])+''.join('d'+str(j)*(n-1) if n>1 else '' for j,n in enumerate(i[1]))
names={L:{dn(k[1:]):k for k in set(DE)|{j for v in DE.values() for j in v} if k[0]==L} for L in (1,2,3)}
rows={l.split()[2]:0 for l in open(B+'rows.txt') if l.startswith('row')}
nl={}; L=0
for l in open(B+'rows.txt'):
    w=l.split()
    if w and w[0]=='L': L=int(w[1]); nl[L]={}
    if w and w[0]=='row' and w[2]!='trace': nl[L][int(w[1])]=w[2]
pr={(2,3):(1,1),(3,5):(2,1),(3,6):(2,2),(3,7):(1,1),(3,20):(2,4),(2,0):None}
sub={}
for a,b in (((3,5),(2,1)),((3,6),(2,2)),((3,7),(1,1)),((3,20),(2,4))): sub[names[b[0]][nl[b[0]][b[1]]]]=names[a[0]][nl[a[0]][a[1]]]
sub[names[2][nl[2][3]]]=sub[names[1][nl[1][1]]]
for L in (1,2): sub[names[L]['0']]=names[3]['0']
def up(v):
    o={}
    for i,x in v.items():
        j=i if i[0]==3 else sub[i]; y=o.get(j,z0)+x
        if y.n: o[j]=y
        else: o.pop(j,None)
    return o
for i in sub:
    a=up(DE.get(i,{})); b=DE.get(sub[i],{}); assert set(a)==set(b) and all((a[k]+-b[k]).n==0 for k in a),i
W=[up(x) for x in W]; print('product relations respect d/ds; masters',len(W[0]),flush=True)
BL=store.load(open(B+'lat2.json','r')); T3=pw(T,3); ALL={}
for i,rh in store.load(open(B+'cand.json','r')): ALL[i]=rh
for i,k,rh in store.load(open(B+'redall.json','r')): ALL[i]=rh
P=[];labs=[];nmC=[]
for x in BL:
    if x[0]=='master': k={'0':3,'25':1,'29d5':1}[x[1]] if x[1] in ('0','25','29d5') else 0; assert x[1] in ('0','25','29d5','25d5','25d3','32d5','35','35d6','43','43d7'); m=names[3][x[1]]; P.append({m:T3*pw(F(d-4),k)}); labs.append((m[1:],k)); nmC.append('t^%d*%s'%(k,x[1]) if k else x[1])
    else:
        r,h=load(ALL[x[2]]); h=h if not isinstance(h,int) else one*h; P.append(up({(3,)+j:T3*F(y,h) for j,y in r.items()})); labs.append((x[2],0)); nmC.append(x[0])
assert len(P)==36
key3=Solver(M[3]).key; eq=[(dict(P[i]),{i:u1}) for i in range(36)]; sol={}
while eq:
    k=max((j for a,_ in eq for j in a),key=lambda j:key3(j[1:])); c=[x for x in eq if k in x[0]]; r=min(c,key=lambda x:(len(x[0]),len(x[1]),len(x[0][k].n.to_dict()))); eq.remove(r)
    iv=r[0][k].inv(); a=lin((iv,{j:x for j,x in r[0].items() if j!=k})); b=lin((iv,r[1])); sol[k]=(a,b)
    eq=[(lin((u1,{j:x for j,x in y[0].items() if j!=k}),(-y[0][k],a)),lin((u1,y[1]),(-y[0][k],b))) if k in y[0] else y for y in eq]
def toC(v):
    v=dict(v); o={}
    while v:
        k=max(v,key=lambda j:key3(j[1:])); x=v.pop(k); a,b=sol[k]; v=lin((u1,v),(-x,a)); o=lin((u1,o),(x,b))
    return o
print('%.0fs'%(time.time()-t0),'masters solved',len(sol),flush=True)
w=[toC(x) for x in W]; print('%.0fs W done'%(time.time()-t0),flush=True)
AC=[toC(D_(P[i])) for i in range(36)]; print('%.0fs system done'%(time.time()-t0),flush=True)
store.dump(dict(names=nmC,labels=labs,w=[{i:(x.n.to_dict(),x.m.to_dict()) for i,x in v.items()} for v in w],A=[{i:(x.n.to_dict(),x.m.to_dict()) for i,x in v.items()} for v in AC]),open(B+'exactF.json','w'))
def order(x):
    k=0; m=x.m
    while True:
        y=m//(d-4)
        if y*(d-4)!=m: return k
        m=y;k+=1
def size(x): t=list(x.n.to_dict().items())+list(x.m.to_dict().items()); return max(a for (a,b),c in t),max(b for (a,b),c in t),max(abs(int(c)).bit_length() for _,c in t)
print('W0: entries',len(w[0]),'poles at d=4',{nmC[i]:order(x) for i,x in w[0].items() if order(x)},'W1:',{nmC[i]:order(x) for i,x in w[1].items()})
print('A: entries',sum(map(len,AC)),'poles at d=4',sum(order(x)>0 for v in AC for x in v.values()))
print('sizes (deg d, deg s, bits): W0',max(size(x) for x in w[0].values()),'A',[max(size(x)[k] for v in AC for x in v.values()) for k in range(3)])
