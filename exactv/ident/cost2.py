from cost import *; import itertools,random
fromP=lambda P:{tuple(map(int,e)):int(c.p) for e,c in P.to_dict().items()}
N,DEL,ND=load(); s1,s2,s3,c11,c12,c13,c22,c23,c33,d=X
print('fgNum symmetric under k1<->k2:',N.compose(s2,s1,s3,c22,c12,c23,c11,c13,c33,d,ctx=M)==N,'| fgDel:',DEL.compose(s2,s1,s3,c22,c12,c23,c11,c13,c33,d,ctx=M)==DEL)
T=table(['SetECertF3gData0.lean','SetECertF3gData1.lean'],'f3gTarget')+table(['SetETraceCompletionDEFG.lean'],'f3gScalelessCompletion'); nu=[1,1,1,2,3,2,2,0,0]
co=lambda t:tuple(c for c in t[1])
def merged(T):
    r={}
    for t,c in T:
        p=r.setdefault(tuple(t),[0]*12)
        for i,x in enumerate(c): p[i]+=x
    return {k:v for k,v in r.items() if any(v)}
sw=lambda t:(t[1],t[0],t[2],t[6],t[4],t[5],t[3],t[8],t[7]); mt=merged(T); print('label table symmetric:',{sw(k):v for k,v in mt.items()}==mt,'distinct labels',len(mt),'of',len(T),'; self-mirror',sum(sw(k)==k for k in mt))
mir={}
for k,v in mt.items():
    m=mir.setdefault(sw(k),[0]*12)
Ds=[den([l[0]-l[2],l[1]-l[2],l[2]],x,l[2]) for l,x in zip(fgLine,fgExt)]
R=expand(T,nu,Ds,[5,4,2,7,8,3,6,1,0]); rep('expand in the affine basis (d symbolic)')
G={}
for m,v in R.items(): G.setdefault(grade(m),{})[m]=v
print('components',len(G),'terms of R',len(R),'swap symmetric R:',all(G[(b,a,c)].keys()=={(m[1],m[0],m[2],m[6],m[4],m[7],m[3],m[5],m[8],m[9]) for m in p} for (a,b,c),p in G.items()))
sel={k:v for k,v in G.items() if k[0]>=k[1]}
best=None; random.seed(1); base0=[8,2,6,3,7,5,4,0,1]; big=sorted(sel,key=lambda k:-len(sel[k]))[:6]; orders=[base0,[0,1,2,3,4,5,6,7,8],[4,5,7,3,6,8,0,1,2],[0,1,2,4,5,7,3,6,8],[3,6,8,4,5,7,0,1,2],[2,8,5,7,0,3,4,1,6],[4,7,5,0,1,2,3,6,8],[8,7,5,2,6,4,1,3,0]]+[random.sample(range(9),9) for _ in range(12)]
for vs in orders:
    CNT.clear(); [mean(sel[k],vs) for k in big]; r=CNT['cell']+CNT['merge']
    if best is None or r<best[0]: best=(r,vs)
print('best order for the mean',best)
def total(S,vs):
    r=[]
    for k,Rk in S.items(): CNT.clear(); Q=mean(Rk,vs); r.append((CNT['cell']+CNT['merge'],k,len(Rk),len(Q)))
    CNT.clear(); return sorted(r,reverse=True)
t=total(G,best[1]); print('all components: steps',sum(x[0] for x in t),'largest',t[:2]); t=total(sel,best[1]); print('half (n1>=n2): components',len(t),'steps',sum(x[0] for x in t),'terms',sum(x[3] for x in t),'largest',t[:2])
caps=100000; bins=[]
for x in t:
    for b in bins:
        if b[0]+x[0]<=max(caps,t[0][0]): b[0]+=x[0]; b[1]+=1; break
    else: bins.append([x[0],1])
print('packing into checks of at most',max(caps,t[0][0]),'steps:',len(bins),'checks for the half')
Qg={}
for k in G: Qg.update(mean(G[k],best[1]))
CNT.clear(); PEAK[0]=0
# Lean's polynomial in the affine basis: compare with fgNum: s3 = t - s1 - s2 + 1 etc.
L=N.compose(s1,s2,s3-s1-s2+1,c11,c12,c13-c11-c12,c22,c23-c12-c22,c33+c11+c22-2*c13-2*c23+2*c12,d,ctx=M); print('mean of the shifted integrand = shifted mean (gPhi, shift lemma) on fgNum:',fromP(L)==Qg)
J=json.load(open('../at/f3g.json')); an=J['atomnames']; T1=J['terms'][0]['num']; w=[m for m in T1 if any(an[a] in('u0','u1') for a,k in m[1])]; print('data term 1: monomials with u0,u1:',len(w),'of',len(T1),'max power',max(k for m in w for a,k in m[1] if an[a] in ('u0','u1')))
# letter A from the data polynomial: derivative in c33, then t3 -> y(t1+t2-1), c13 -> y(c11+c12), c23 -> y(c12+c22), c33 -> y^2(...)   (digit 2 plays y)
D33={}
for m,v in Qg.items():
    if m[8]: k=list(m); k[8]-=1; D33[tuple(k)]=v*m[8]
print('terms with c33 after the derivative',len(D33),'by degree in k3',dict(sorted(collections.Counter(grade(m)[2] for m in D33).items())))
y=2; H=[{E_(i):1} for i in range(9)]; H[2]={E_(y,0):1,E_(y,1):1,E_(y):-1}; H[5]={E_(y,3):1,E_(y,4):1}; H[7]={E_(y,4):1,E_(y,6):1}; H[8]={E_(y,y,3):1,E_(y,y,4):2,E_(y,y,6):1}
CNT.clear(); tot=0
for n3 in sorted({grade(m)[2] for m in D33}):
    P={m:v for m,v in D33.items() if grade(m)[2]==n3}
    M_={}
    for m,v in P.items(): M_.setdefault((m[2],m[5],m[7],m[8],0,0,0,0,0),{})[(m[0],m[1],0,m[3],m[4],0,m[6],0,0,m[9])]=v
    Tt=[H[2],H[5],H[7],H[8]]; Z_=run(lambda v,p:tree([shift(p,k,c) for k,c in Tt[v].items()]),[3,2,1,0],M_); tot+=len(Z_); rep('  letter A, degree %d in k3: result %d terms'%(n3,len(Z_)))
print('letter A terms',tot)
# Delta
TD_=table(['SetEF3gSharpTable.lean'],'fgDelLabels'); DD=[den(l,x) for l,x in zip(fgLine,fgExt)]
RD=expand(TD_,[1,1,0,2,3,0,2,0,0],DD,[0,1,3,4,6,2,5,7,8]); QD=mean(RD,[6,1,3,0,4,2,5,7,8]); rep('Delta: expand + mean'); print('   R',len(RD),'Q',len(QD),QD==fromP(DEL))
# P : top weight, modulo s2,s3,c12,c13
def comp5(P,w,z): return {m:v for m,v in P.items() if sum(m[i] for i in w)==5 and not any(m[i] for i in z)}
qP=comp5(fromP(N),(6,7,8),(1,2,4,5)); print('letter P in the variables of Lean:',len(qP),'terms; variables',{i for m in qP for i in range(9) if m[i]})
W=lambda m:grade(m)[1]+grade(m)[2]
R0=expand(T,nu,DD,[5,4,2,7,8,3,6,1,0]); CNT.clear(); Rt={m:v for m,v in R0.items() if W(m)==10}; Q_=mean(Rt,best[1]); rep('letter P: mean of the top part (R %d terms)'%len(Rt)); print('   max weight in R',max(map(W,R0)))
RA=[m for m in qP]
