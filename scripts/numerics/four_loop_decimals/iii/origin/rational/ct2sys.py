import sys,os,pickle,collections; sys.path.insert(0,'..'); os.chdir('ct2')

os.chdir('..'); from asm import X,I,INF,parse; os.chdir('ct2')
from recon import *; from addw import B; from math import comb
Z=X(0,INF,INF); O,Tg=pickle.load(open('ct.pkl','rb'))
BN=['S212','S312','S213','V','Tt','tt','Bt','M8','S3']; n=len(BN); TS=list(range(1001,1033)); MS=list(range(1,11))
D={}
for t in B:
    L=[l for l in open('ibp/%s.vals'%t) if l[0] in 'TW']; pts=[];
    for l in L:
        if l.startswith('TARGET'): pts.append({})
        else: w,d=parse(l);pts[-1][tuple(map(int,w[1:].split(',')))]=d
    D[t]=pts
def solve(Dp,basis,vecs):
    ms=sorted({m for l in list(basis)+[] for m in Dp[l]}); N=len(basis); assert len(ms)==N,(ms,basis)
    A=[[Dp[l].get(m,Z) for l in basis]+[v.get(m,Z) for v in vecs] for m in ms];used=[]
    for v in vecs: assert set(k for k in v if v[k].u)<=set(ms)
    for c in range(N):
        p=min((i for i in range(N) if i not in used and A[i][c].u),key=lambda i:A[i][c].v);used.append(p);iv=A[p][c].inv();A[p]=[a*iv if a.u else a for a in A[p]]
        for i in range(N):
            if i!=p and A[i][c].u: f=-A[i][c];A[i]=[a+f*b if b.u else a for a,b in zip(A[i],A[p])]
    return [[A[used[c]][N+t] for c in range(N)] for t in range(len(vecs))]
names=list(Tg); val=collections.defaultdict(dict) # val[key][T,m]
for t in B:
    ph=int(t[1]); fam=t[0].lower(); bn=[b for b in BN if b in B[t]]; bl=[B[t][b]+(1,0,0,0) for b in bn]
    for im,m in enumerate(MS):
        d=4+(m-1)*q+q  # actual dimension 4+mq
        for iT,T in enumerate(TS):
            Dp=D[t][im*len(TS)+iT]; vecs=[];keys=[]
            for k in names:
                if k[0]!=fam: continue
                v={}
                for lab,c in Tg[k].items():
                    cc=sum(x*d**i for i,x in enumerate(c)); a=1-lab[ph]
                    for j in range(a+1):
                        l=list(lab);l[ph]=1-j; f=I(cc*comb(a,j)*T**(a-j))
                        for g,e in Dp[tuple(l)+(1,0,0,0)].items(): x=e*f;v[g]=v[g]+x if g in v else x
                vecs.append(v);keys.append(k)
            if t=='A1':
                for b,l in zip(bn,bl):
                    if l[ph]: u=list(l);u[ph]+=1; vecs.append({g:e*I(l[ph]) for g,e in Dp[tuple(u)].items()})
                    else: vecs.append({})
                    keys.append(('D',b))
            S=solve(Dp,bl,vecs)
            for k,s in zip(keys,S):
                for b,x in zip(bn,s):
                    if x.u: 
                        q0=val[k,b] ; q0[T,m]=q0[T,m]+x if (T,m) in q0 else x
stat=[];R={}
for (k,b),v in val.items():
    k0=min(x.v for x in v.values() if x.u); dg=[digits([v.get((T,m),Z) for m in MS],k0,MS) for T in TS]; NO=6
    for o in range(NO):
        e=min(x[o][1] for x in dg); r=ratT(TS,[x[o][0]%q**e for x in dg],e,stat)
        if r: R[k,b,k0+o]=r
print('bits of coefficients against modulus digits',max(stat),sorted(collections.Counter(s[0]//5*5 for s in stat).items()),min(s[1] for s in stat))
print('derivative poles',sorted({o for (k,b,o) in R if k[0]=='D'}),{k:min(o for (kk,b,o) in R if kk==k) for k in names})
for b in BN: print(b,'<-',{c for (k,c,o) in R if k==('D',b) and o==0})
pickle.dump((BN,R),open('ct2.pkl','wb'))
