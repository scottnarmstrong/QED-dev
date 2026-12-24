"""Lean polynomial fhNum of SetEF3hSharpDefs (literal transcription, exact, d symbolic) and the tables of SetEF3hSharpTable. Output lnum_h.pkl."""
import lnum; from lnum import *; import resource
hLine=[[1,0,0],[0,1,0],[0,0,1],[1,0,0],[1,1,0],[1,0,1],[1,1,0],[1,0,1],[0,1,1]]; hExt=[0,0,0,1,1,1,0,0,0]; hNuL=[1,1,1,4,2,2,0,0,0]
LS[:]=[sum((L[j]*X[j] for j in range(3)),zero) for L in hLine]; LC[:]=[[sum((L[k]*X[C3[j][k]] for k in range(3)),zero) for j in range(3)] for L in hLine]
MUL[:]=[d*sum((L[j]*LC[i][j] for j in range(3)),zero)-LS[i]**2+2*hExt[i]*LS[i] for i,L in enumerate(hLine)]
DER[:]=[[2*LC[i][j]*(hExt[i]-LS[i]) for j in range(3)]+[-2*LC[i][a]*LC[i][b] for a,b in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))] for i in range(9)]; MEMO.clear(); MEMO[(0,)*9]=one
def labels(): return table(['SetECertF3hData0.lean'],'f3hTarget'),table(['SetETraceCompletionHIJ.lean'],'f3hScalelessCompletion')
TN=['01','02','10','03','11','04','12','20','05','13','21','06','14','22','15','23','24']
def tabs():
    t=show('SetEF3hSharpTable.lean'); m=re.search(r'def fhTabN : LinComb :=(.*?)\n\n',t,re.S); names=re.findall(r'fhTabN(\d\d)',m[1]); assert sorted(names)==sorted(TN) and '++' in m[1],names
    def one_(n):
        i=re.search(r'def %s : LinComb :=\s*'%n,t).end(); k=0
        for j in range(i,len(t)):
            k+=(t[j]=='[')-(t[j]==']')
            if k==0: break
        return ast.literal_eval(re.sub(r'\s+',' ',t[i:j+1]))
    return dict(N=[r for n in names for r in one_('fhTabN'+n)],A=one_('fhTabA'),AB=one_('fhTabAB'))
def load_h(): return M.from_dict({e:fmpq(c) for e,c in pickle.load(open('lnum_h.pkl','rb')).items()})
if __name__=='__main__':
    T,S=labels(); t0=time.time(); print('labels',len(T),len(S),'| a priori degree in d',max(len(c)-1+sum(max(n-a,0) for n,a in zip(hNuL,t)) for t,c in T+S))
    N=fgMean(hNuL,T+S); assert all(c.q==1 for c in N.coeffs()); pickle.dump({tuple(map(int,e)):int(c.p) for e,c in N.to_dict().items()},open('lnum_h.pkl','wb'))
    print('fhNum',len(N),'terms',len({e[:9] for e in N.to_dict()}),'monomials without d, degree in d',max(int(e[9]) for e in N.to_dict()),'max exponents',[max(int(e[i]) for e in N.to_dict()) for i in range(10)])
    print('symmetric under k2<->k3:',N.compose(X[0],X[2],X[1],X[3],X[5],X[4],X[8],X[7],X[6],X[9],ctx=M)==N)
    R=tabs(); print('tables: rows',{k:len(v) for k,v in R.items()},'integers',{k:sum(sum(1 for z in c if z) for _,c in v) for k,v in R.items()},'degree in d',{k:max(len(c)-1 for _,c in v) for k,v in R.items()})
    sw=lambda t:(t[2],t[3],t[0],t[1],t[4],t[5])
    for k in ('N','AB'): D_={tuple(t):c for t,c in R[k]}; assert len(D_)==len(R[k]); print('table',k,'symmetric under 1<->2:',all(D_.get(sw(t))==c for t,c in D_.items()))
    print(round(time.time()-t0,1),'s MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)
