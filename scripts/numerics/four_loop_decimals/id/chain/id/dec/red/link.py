"""Matches the relations of the words with the closed system (link.json)."""
import json,sys,math,flint as fl
sys.dont_write_bytecode=True; sys.path.insert(0,'@W@/id/dec/red')
B='@W@/id/dec/'; N=json.load(open(B+'pilot/new.json')); A=json.load(open(B+'pilot/all.json')); J=json.load(open(B+'closed29.json'))
X=fl.fmpz_mpoly_ctx.get(('d','s')); d,s=X.gens(); one=d**0; t=d-4
pol=lambda p:X.from_dict({(a,b):c for a,b,c in p}); lab=lambda k,e:(k,tuple(e)); key=lambda l:sum((x+6)<<(4*j) for j,x in enumerate(l[1]))+(l[0]<<36)
G=None
for a in range(36):
    for b,n,m in J['D'][a]:
        for g,_ in pol(m).factor()[1]:
            if len(g)>10: G=g if G is None else G; assert g in(G,-G)
FAC=[t,s,s+1,s+2,s+4,s+16,t+1,t-1,2*t+s+2,2*t-1,2*t+1,3*t+2,3*t+4,t+4,t-2,G,t+2,t+3,3*t+8]
def fz(p):
    c,f=p.factor(); x=[0]*len(FAC); c=int(c)
    for g,m in f:
        i=next((i for i,h in enumerate(FAC) if h==g or h==-g),None); assert i is not None,g
        if FAC[i]!=g: c*=(-1)**m
        x[i]+=m
    q=one*c
    for h,m in zip(FAC,x): q*=h**m
    assert q==p; return c,x
def tag(C): return ('D' if C['name'][0]=='de' else 'L')+str(C['name'][1])+'x'+''.join(str(z) for z in C['name'][2] if z)
new=[lab(*m['label']) for m in J['masters']]; kk=[m['k'] for m in J['masters']]
S_=1
OLD={}; NEW={}
for C in A['certs']:
    if C['name']=='word': continue
    l=lab(*C['name'][1:]); c,x=fz(pol(C['q'])*C['h']*2*s); OLD[l]=(c,x,[(lab(a,e),pol(p)) for a,e,p in C['mast']],'C'+tag(C)+'E')
for C in N['certs']:
    l=lab(*C['name'][1:]); assert C['h']==1; c,x=fz(pol(C['q'])); NEW[l]=(c,x,[(l,pol(C['q']))]+[(lab(a,e),-pol(p)) for a,e,p in C['mast']],'C'+tag(C)+'E')
def slopes(a): return [(b,pol(n))+fz(pol(m)) for b,n,m in J['D'][a]]
def lcmm(a,b): return a*b//math.gcd(a,b)
def nrm(p): return sum(abs(int(c)) for c in p.coeffs())
def nrmt(p):
    q=p.compose(X.from_dict({(1,0):1,(0,0):4}),s) if len(p) else p
    return sum(abs(int(c))*5**m[0] for m,c in q.to_dict().items())
FN=[nrmt(f) for f in FAC]; FD=[f.degrees()[0] for f in FAC]
def dt(p): return p.degrees()[0] if len(p) else 0
def row(a):
    i=new[a]; its=[]
    dens=[]; SL=slopes(a)
    add=lambda *l:(math.prod(z[0] for z in l),[sum(z) for z in zip(*[z[1] for z in l])] )
    if i in NEW:
        r=NEW[i]; dens.append((-1,add(r),one,one,kk[a],[(l,p.derivative(1)) for l,p in r[2]])); dens.append((1,add(r,r),r[2][0][1].derivative(1),one,kk[a],r[2]))
        for l,p in r[2][1:]: dens.append((-1,add(r,OLD[l]),p,one,kk[a],OLD[l][2]))
    else: dens.append((1,add(OLD[i]),one,one,kk[a],OLD[i][2]))
    for b,n,c,x in SL:
        dens.append((-1,(c,x),one,n,kk[b],[(new[b],one)]))
        if new[b] in NEW: dens.append((1,add((c,x),NEW[new[b]]),one,n,kk[b],NEW[new[b]][2]))
    K=1; e=[0]*len(FAC)
    for _,(c,x),*_ in dens: K=lcmm(K,abs(c)); e=[max(u,v) for u,v in zip(e,x)]
    T={};NN={};D=0
    for sg,(c,x),p,u,k,R in dens:
        z=[v-w for v,w in zip(e,x)]; z[0]+=k; m=p*u*(sg*(K//c)); n=abs(K//c)*nrm(p)*nrmt(u); g=dt(p)+dt(u)
        for h,j,nn,dd in zip(FAC,z,FN,FD): m*=h**j; n*=nn**j; g+=dd*j
        for l,q in R: T[l]=T.get(l,0*one)+m*q; NN[l]=NN.get(l,0)+n*nrm(q); D=max(D,g+dt(q)+1)
    assert not any(len(v) for v in T.values()),(a,'not zero'); W=max(list(NN.values())+[0]).bit_length()+1
    return K,e,W,D,len(dens),sum(len(R) for *_,R in dens)
if __name__=='__main__':
    out=[]
    for a in range(36): r=row(a); out.append(r); print(a,new[a],r,flush=True)
    json.dump([(int(K),[int(z) for z in e],int(W),int(D)) for K,e,W,D,*_ in out],open(B+'red/link.json','w'))
