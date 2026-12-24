"""Literal transcription of the Lean polynomials of SetEF3gSharpDefs (origin/he6): gOp recursion, fgNum, fgDel, fgNumD.  Variables = Fin 10 of Lean.  Exact, d symbolic."""
import subprocess,re,ast,time,pickle,sys
from flint import fmpq_mpoly_ctx,Ordering,fmpq
M=fmpq_mpoly_ctx.get(['s1','s2','s3','c11','c12','c13','c22','c23','c33','d'],Ordering.degrevlex); X=M.gens(); d=X[9]; one=M.constant(1); zero=M.constant(0)
REV='876a3bb3cfe84bbc5aa8a9454bc3008e47ae95b6'
def show(f): return subprocess.run(['git','-C',__import__('os').environ['QED_ROOT'],'show',REV+':QED/ThreeLoopE/'+f],capture_output=True,text=True,check=True).stdout
def table(files,name):
    """all definitions name_0, name_1, ... in numerical order"""
    D={}
    for f in files:
        t=show(f)
        for m in re.finditer(r'def %s_?(\d*) *:[^=]*:=\s*'%name,t):
            i=m.end()
            if t[i]!='[': continue
            k=0
            for j in range(i,len(t)):
                k+=(t[j]=='[')-(t[j]==']')
                if k==0: break
            s=re.sub(r'\.ofNat (\d+)',r'\1',t[i:j+1]); s=re.sub(r'\.negSucc (\d+)',lambda z:str(-int(z[1])-1),s); D[int(m[1] or -1)]=ast.literal_eval(re.sub(r'\s+',' ',s))
    ks=sorted(D); assert ks==[-1] or ks==list(range(len(ks))),ks
    return [x for k in ks for x in D[k]]
C3=[[3,4,5],[4,6,7],[5,7,8]]
fgLine=[[1,0,0],[0,1,0],[0,0,1],[1,0,0],[1,1,0],[1,1,1],[0,1,0],[1,0,1],[0,1,1]]; fgExt=[0,0,0,1,1,1,1,0,0]
LS=[sum((L[j]*X[j] for j in range(3)),zero) for L in fgLine]
LC=[[sum((L[k]*X[C3[j][k]] for k in range(3)),zero) for j in range(3)] for L in fgLine]
MUL=[d*sum((L[j]*LC[i][j] for j in range(3)),zero)-LS[i]**2+2*fgExt[i]*LS[i] for i,L in enumerate(fgLine)]
DER=[[2*LC[i][j]*(fgExt[i]-LS[i]) for j in range(3)]+[-2*LC[i][a]*LC[i][b] for a,b in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))] for i in range(9)]
def gOp(i,P):
    r=MUL[i]*P
    for x in range(9):
        q=P.derivative(x)
        if q!=0: r=r-DER[i][x]*q
    return r
MEMO={(0,)*9:one}
def gOpPow(k):
    """foldr over 0..8: line 0 is applied last"""
    k=tuple(k)
    if k not in MEMO: i=next(i for i in range(9) if k[i]); MEMO[k]=gOp(i,gOpPow(k[:i]+(k[i]-1,)+k[i+1:]))
    return MEMO[k]
def gDim(p):
    r=zero
    for a in reversed(p): r=a+d*r
    return r
def fgMean(nu,labels):
    r=zero
    for t,c in labels: r=r+gDim(c)*(1 if sum(t)%2==0 else -1)*gOpPow([max(n-a,0) for n,a in zip(nu,t)])
    return r
def build():
    T=table(['SetECertF3gData0.lean','SetECertF3gData1.lean'],'f3gTarget'); S=table(['SetETraceCompletionDEFG.lean'],'f3gScalelessCompletion'); L=table(['SetEF3gSharpTable.lean'],'fgDelLabels'); t0=time.time()
    print('labels',len(T),len(S),len(L),'max |t|',max(sum(max(n-a,0) for n,a in zip([1,1,1,2,3,2,2,0,0],t)) for t,c in T+S))
    N=fgMean([1,1,1,2,3,2,2,0,0],T+S); print('fgNum',len(N),'terms',round(time.time()-t0,1),'s; memo',len(MEMO),flush=True)
    D=fgMean([1,1,0,2,3,0,2,0,0],L); L346=gOpPow((0,0,0,1,1,0,1,0,0)); s3,c33=X[2],X[8]
    H=64*(d-1)*(d-2)*(8*s3-2*(d-2)*s3**3+2*(d-2)*((d+2)*s3-4)*c33); ND=H*L346; print('fgDel',len(D),'E[D3D4D6]',len(L346),'fgNumD',len(ND),round(time.time()-t0,1),'s')
    return N,D,ND
if __name__=='__main__':
    R=build(); pickle.dump([{tuple(map(int,e)):(int(c.p),int(c.q)) for e,c in P.to_dict().items()} for P in R],open('lnum.pkl','wb')); import resource; print('MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)
else:
    def load(): return [M.from_dict({e:fmpq(*c) for e,c in P.items()}) for P in pickle.load(open('lnum.pkl','rb'))]
