from cost import *
T=table(['SetECertF3gData0.lean','SetECertF3gData1.lean'],'f3gTarget')+table(['SetETraceCompletionDEFG.lean'],'f3gScalelessCompletion'); nu=[1,1,1,2,3,2,2,0,0]
Ds=[den([l[0]-l[2],l[1]-l[2],l[2]],x,l[2]) for l,x in zip(fgLine,fgExt)]
S={}
for j in range(6):
    L=[(t,[0]*j+[c[j]]) for t,c in T if len(c)>j and c[j]]; CNT.clear(); PEAK[0]=0; R=expand(L,nu,Ds,[5,4,2,7,8,3,6,1,0]); rep('expand, coefficient of d^%d: %d labels, R_j %d terms'%(j,len(L),len(R)))
    for k,v in R.items(): S[k]=S.get(k,0)+v
print('sum terms',len({k for k,v in S.items() if v}))
