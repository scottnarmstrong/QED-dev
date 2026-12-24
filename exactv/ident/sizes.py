from lnum import *; import json,collections
N,DEL,ND=load()
def info(nm,P):
    D=P.to_dict(); ms={tuple(map(int,e[:9])) for e in D}; print(nm,'terms',len(D),'monomials without d',len(ms),'deg d',max(int(e[9]) for e in D),'max |coef|',max(abs(int(c.p)) for c in D.values()),'integral',all(int(c.q)==1 for c in D.values()))
info('fgNum',N); info('fgDel',DEL); info('fgNumD',ND)
# linear change k5 = k0+k1+k2 : s3 = t - s1 - s2, etc.
s1,s2,s3,c11,c12,c13,c22,c23,c33,d=X
L=N.compose(s1,s2,s3-s1-s2,c11,c12,c13-c11-c12,c22,c23-c12-c22,c33+c11+c22-2*c13-2*c23+2*c12,d,ctx=M); info('fgNum in (k0,k1,k0+k1+k2)',L)
J=json.load(open('../at/f3g.json'))
for t in J['terms']: print(t['name'],'monomials',len(t['num']),'integers',sum(len(m[0]) for m in t['num']),'deg d',max(len(m[0]) for m in t['num'])-1)
T=table(['SetECertF3gData0.lean','SetECertF3gData1.lean'],'f3gTarget')+table(['SetETraceCompletionDEFG.lean'],'f3gScalelessCompletion'); print('label integers',sum(len(c) for _,c in T),'deg d',max(len(c) for _,c in T)-1)
import collections
g=collections.Counter()
for e in L.to_dict():
    e=list(map(int,e)); g[(e[0]+2*e[3]+e[4]+e[5],e[1]+e[4]+2*e[6]+e[7],e[2]+e[5]+e[7]+2*e[8])]+=1
print('multidegree components',len(g),'largest',g.most_common(5))
