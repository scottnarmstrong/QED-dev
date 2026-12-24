"""Literal transcription of the Lean polynomial iNum of SetEF3iSharpDefs (origin/he6), exact, d symbolic; output lnum_i.pkl."""
import lnum; from lnum import *; import resource
iLine=[[1,0,0],[0,1,0],[0,0,1],[1,0,0],[1,1,0],[1,1,1],[1,0,1],[1,1,0],[1,0,1]]; iExt=[0,0,0,1,1,1,1,0,0]; iNuL=[1,1,1,3,2,2,2,0,0]
LS[:]=[sum((L[j]*X[j] for j in range(3)),zero) for L in iLine]; LC[:]=[[sum((L[k]*X[C3[j][k]] for k in range(3)),zero) for j in range(3)] for L in iLine]
MUL[:]=[d*sum((L[j]*LC[i][j] for j in range(3)),zero)-LS[i]**2+2*iExt[i]*LS[i] for i,L in enumerate(iLine)]
DER[:]=[[2*LC[i][j]*(iExt[i]-LS[i]) for j in range(3)]+[-2*LC[i][a]*LC[i][b] for a,b in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))] for i in range(9)]; MEMO.clear(); MEMO[(0,)*9]=one
def labels(): return table(['SetECertF3iData0.lean','SetECertF3iData1.lean'],'f3iTarget'),table(['SetETraceCompletionHIJ.lean'],'f3iScalelessCompletion')
def load_i(): return M.from_dict({e:fmpq(c) for e,c in pickle.load(open('lnum_i.pkl','rb')).items()})
if __name__=='__main__':
    T,S=labels(); t0=time.time(); print('labels',len(T),len(S),'max number of insertions',max(sum(max(n-a,0) for n,a in zip(iNuL,t)) for t,c in T+S),'a priori degree in d',max(len(c)-1+sum(max(n-a,0) for n,a in zip(iNuL,t)) for t,c in T+S))
    N=fgMean(iNuL,T+S); assert all(c.q==1 for c in N.coeffs()); pickle.dump({tuple(map(int,e)):int(c.p) for e,c in N.to_dict().items()},open('lnum_i.pkl','wb'))
    sw=lambda t:tuple(t[i] for i in (0,2,1,3,6,5,4,8,7)); L={}
    for t,c in T+S: L[tuple(t)]=[x+y for x,y in __import__('itertools').zip_longest(L.get(tuple(t),[]),c,fillvalue=0)]
    st=lambda c:(lambda c:[c.pop() for _ in list(c) if c and c[-1]==0] and c or c)(list(c))
    print('iNum',len(N),'terms',len({e[:9] for e in N.to_dict()}),'monomials without d, degree in d',max(int(e[9]) for e in N.to_dict()),'memo',len(MEMO),round(time.time()-t0,1),'s MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)
    print('label table symmetric k2<->k3:',all(st(L.get(sw(t),[]))==st(c) for t,c in L.items()),'iNum symmetric:',N.compose(X[0],X[2],X[1],X[3],X[5],X[4],X[8],X[7],X[6],X[9],ctx=M)==N)
    for w,n in (((8,),'c33'),((6,),'c22'),((6,7,8),'P'),((3,),'c11')): print('largest weight',n,max(sum(int(e[i]) for i in w) for e in N.to_dict()))
