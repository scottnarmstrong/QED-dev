"""Literal transcription of the Lean polynomials bNum, bDel, E[D3 D4 D5] of SetEF3bSharpDefs (origin/he6), exact, d symbolic; output lnum_b.pkl."""
import lnum; from lnum import *; import resource
bLine=[[1,0,0],[0,1,0],[0,0,1],[1,0,0],[1,1,0],[0,1,0],[0,1,1],[1,0,1],[0,1,1]]; bExt=[0,0,0,1,1,1,1,0,0]; bNuL=[1,1,1,2,2,3,2,0,0]; bNuR=[1,1,0,2,2,3,0,0,0]
LS[:]=[sum((L[j]*X[j] for j in range(3)),zero) for L in bLine]; LC[:]=[[sum((L[k]*X[C3[j][k]] for k in range(3)),zero) for j in range(3)] for L in bLine]
MUL[:]=[d*sum((L[j]*LC[i][j] for j in range(3)),zero)-LS[i]**2+2*bExt[i]*LS[i] for i,L in enumerate(bLine)]
DER[:]=[[2*LC[i][j]*(bExt[i]-LS[i]) for j in range(3)]+[-2*LC[i][a]*LC[i][b] for a,b in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))] for i in range(9)]; MEMO.clear(); MEMO[(0,)*9]=one
def labels(): return table(['SetECertF3bData%d.lean'%i for i in range(4)],'f3bTarget'),table(['SetETraceCompletionABC.lean'],'f3bScalelessCompletion'),table(['SetEF3bSharpTable.lean'],'bDel')
def load_b(): return [M.from_dict({e:fmpq(c) for e,c in P.items()}) for P in pickle.load(open('lnum_b.pkl','rb'))]
if __name__=='__main__':
    T,S,L=labels(); t0=time.time(); ins=lambda nu,T:max(sum(max(n-a,0) for n,a in zip(nu,t)) for t,c in T); ap=lambda nu,T:max(len(c)-1+sum(max(n-a,0) for n,a in zip(nu,t)) for t,c in T)
    print('labels',len(T),len(S),'insertion labels',len(L),'| max insertions',ins(bNuL,T+S),ins(bNuR,L),'| a priori degree in d',ap(bNuL,T+S),ap(bNuR,L))
    R=[fgMean(bNuL,T+S),fgMean(bNuR,L),gOpPow((0,0,0,1,1,1,0,0,0))]; assert all(c.q==1 for P in R for c in P.coeffs())
    for n,P in zip(('bNum','bDel','E[D3 D4 D5]'),R): print(n,len(P),'terms',len({e[:9] for e in P.to_dict()}),'monomials without d, degree in d',max(int(e[9]) for e in P.to_dict()),'max exponents',[max(int(e[i]) for e in P.to_dict()) for i in range(10)])
    pickle.dump([{tuple(map(int,e)):int(c.p) for e,c in P.to_dict().items()} for P in R],open('lnum_b.pkl','wb')); print(round(time.time()-t0,1),'s MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)
