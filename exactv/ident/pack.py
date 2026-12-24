from cost import *
fromP=lambda P:{tuple(map(int,e)):int(c.p) for e,c in P.to_dict().items()}
T=table(['SetECertF3gData0.lean','SetECertF3gData1.lean'],'f3gTarget')+table(['SetETraceCompletionDEFG.lean'],'f3gScalelessCompletion')
Ds=[den([l[0]-l[2],l[1]-l[2],l[2]],x,l[2]) for l,x in zip(fgLine,fgExt)]
R=expand(T,[1,1,1,2,3,2,2,0,0],Ds,[5,4,2,7,8,3,6,1,0]); G={}
for m,v in R.items(): G.setdefault(grade(m),{})[m]=v
r=[]; mx=0
for k,p in G.items(): CNT.clear(); Q=mean(p,[8,7,5,2,6,4,1,3,0]); r.append(CNT['cell']+CNT['merge']); assert all(grade(m)==k for m in Q); mx=max([mx]+[max(m) for m in Q])
r.sort(reverse=True); b=[]
for x in r:
    for i in range(len(b)):
        if b[i]+x<=r[0]: b[i]+=x; break
    else: b.append(x)
print('checks without symmetry',len(b),'steps',sum(r),'max digit',mx,'max digit of R',max(max(m) for m in R)); 
