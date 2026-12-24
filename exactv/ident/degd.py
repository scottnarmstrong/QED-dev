"""degree in d of the f3g identities; common factors; cost at one integer d against d symbolic"""
from cost import *; import functools
from flint import fmpq_poly
fromP=lambda P:{tuple(map(int,e)):int(c.p) for e,c in P.to_dict().items()}
def content(D):
    r={}
    for m,v in D.items(): r.setdefault(m[:9],{})[m[9]]=v
    g=None
    for p in r.values():
        q=fmpq_poly([p.get(i,0) for i in range(max(p)+1)]); g=q if g is None else g.gcd(q)
        if g.degree()==0: break
    return g.factor()[1] if g.degree()>0 else 1
def info(nm,D): print('%-34s terms %6d  monomials %5d  deg d %2d  common factor %s'%(nm,len(D),len({m[:9] for m in D}),max(m[9] for m in D),content(D)),flush=True)
def st(f): CNT.clear(); PEAK[0]=0; r=f(); s=CNT['cell']+CNT['merge']; CNT.clear(); return r,s
T=table(['SetECertF3gData0.lean','SetECertF3gData1.lean'],'f3gTarget')+table(['SetETraceCompletionDEFG.lean'],'f3gScalelessCompletion'); nu=[1,1,1,2,3,2,2,0,0]
print('a priori bound of the degree of fgNum in d, max over labels of (deg of coefficient + number of insertions):',max(len(c)-1+sum(max(n-a,0) for n,a in zip(nu,t)) for t,c in T))
Ds=[den([l[0]-l[2],l[1]-l[2],l[2]],x,l[2]) for l,x in zip(fgLine,fgExt)]; vs=[5,4,2,7,8,3,6,1,0]; vm=[8,7,5,2,6,4,1,3,0]
R,a=st(lambda:expand(T,nu,Ds,vs)); R5,b=st(lambda:expand(T,nu,Ds,vs,5)); info('G1 integrand R',R); print('    steps: d symbolic',a,' at one d',b)
G={}
for m,v in R.items(): G.setdefault(grade(m),{})[m]=v
tot=t5=0; Q={}; best={}
for k,p in G.items():
    q,s=st(lambda:mean(p,vm)); Q.update(q); tot+=s; dg=max(m[9] for m in q); _,s5=st(lambda:mean(fixd(p,5),vm,5)); t5+=s5; best[k]=(dg,s,s5)
info('G2 mean T (affine basis)',Q); print('    steps by multidegree: d symbolic',tot,' at one d',t5,' -> interpolation with 11 nodes',11*t5,'; nodes = degree+1 per component',sum((x[0]+1)*x[2] for x in best.values()),'; degrees',sorted(collections.Counter(x[0] for x in best.values()).items()))
N,DEL,ND=load(); info('fgNum, original variables',fromP(N))
q={m:v for m,v in fromP(N).items() if m[6]+m[7]+m[8]==5 and not any(m[i] for i in (1,2,4,5))}; info('G5 letter P',q)
info('G8 letter A = d/dc33 of T',{m:v for m,v in Q.items() if m[8]}); info('G9 Delta',fromP(DEL)); info('G11 fgNumD',fromP(ND)); info('G11 E[D3 D4 D6]',fromP(gOpPow((0,0,0,1,1,0,1,0,0))))
TD_=table(['SetEF3gSharpTable.lean'],'fgDelLabels'); D0=[den(l,x) for l,x in zip(fgLine,fgExt)]
def dl(n): RD=expand(TD_,[1,1,0,2,3,0,2,0,0],D0,[0,1,3,4,6,2,5,7,8],n); return mean(RD,[6,1,3,0,4,2,5,7,8],n)
print('G9 steps: d symbolic',st(lambda:dl(None))[1],' at one d',st(lambda:dl(5))[1])
J=json.load(open('../at/f3g.json')); 
for t in J['terms']: print('data',t['name'],'deg d',max(len(m[0]) for m in t['num'])-1)
