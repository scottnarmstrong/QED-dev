"""Cost model of the kernel evaluator eRun (SetEGaussRun): cells written by eShift/eLow, merges in tree/addE, list traversals.  Calibration: the published check hChk n of f3h (about 7 GB each)."""
from lnum import *; import math,collections,json,sys
sys.setrecursionlimit(10000); CNT=collections.Counter(); PEAK=[0]
def add(p,q,c=1):
    CNT['merge']+=len(p)+len(q); r=dict(p)
    for k,v in q.items():
        v=r.get(k,0)+c*v
        if v: r[k]=v
        else: r.pop(k,None)
    return r
def tree(L):
    L=[x for x in L]
    while len(L)>1: L=[add(L[i],L[i+1]) if i+1<len(L) else L[i] for i in range(0,len(L),2)]
    return L[0] if L else {}
def shift(p,k,c): CNT['cell']+=len(p); return {tuple(map(int.__add__,m,k)):v*c for m,v in p.items()}
def low(p,y,k,c):
    CNT['cell']+=len(p); r={}
    for m,v in p.items():
        if m[y]: t=list(map(int.__add__,m,k)); t[y]-=1; r[tuple(t)]=v*c*m[y]
    return r
def run(act,vs,M):
    """M: {letters: poly}"""
    CNT['trav']+=len(M)
    if not M: return {}
    if not vs: return tree(list(M.values()))
    v=vs[0]; a=run(act,vs[1:],{k:c for k,c in M.items() if not k[v]}); b=run(act,vs,{k[:v]+(k[v]-1,)+k[v+1:]:c for k,c in M.items() if k[v]}); r=add(a,act(v,b)) if b else a; PEAK[0]=max(PEAK[0],len(r)); return r
E_=lambda *i:tuple(sum(j==k for j in i) for k in range(10)); c_=lambda a,b:C3[a][b]
def opU(a): return [(E_(a),-1)],[(j,E_(c_(a,j)),1) for j in range(3)]
def opQ(a,b): return [(E_(9,c_(a,b)),1),(E_(a,b),-1)],[(j,E_(c_(z,j),w),1) for j in range(3) for z,w in ((a,b),(b,a))]+[(c_(j,k),E_(c_(z,j),c_(w,k)),1) for j,k in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2)) for z,w in ((a,b),(b,a))]
OPS=[opU(0),opU(1),opU(2)]+[opQ(a,b) for a,b in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))]
def fixd(p,n):
    r={}
    for m,v in p.items(): k=m[:9]+(0,); r[k]=r.get(k,0)+v*n**m[9]
    return {k:v for k,v in r.items() if v}
def den(v,e,w=0,cst=0):
    """D of the line l = v.k + w p in the packed variables u_a,q_ab (u_a = k_a.p up to the sign of Lean): l^2 - 2 e l.p ; w = shift"""
    r={}
    for a in range(3):
        r[E_(a)]=r.get(E_(a),0)+(-2*(e-w)*v[a])
        for b in range(a,3): r[E_(c_(a,b))]=v[a]*v[b]*(1 if a==b else 2)
    r[E_()]=2*e*w-w*w; return {k:c for k,c in r.items() if c}
def expand(labels,nu,D,vs,n=None):
    M={}
    for t,c in labels:
        k=tuple(max(a-b,0) for a,b in zip(nu,t)); sg=(-1)**(sum(t)%2); p={(0,)*9+(i,):sg*x for i,x in enumerate(c) if x}; M[k]=fixd(p,n) if n is not None else p
    return run(lambda v,p:tree([shift(p,k,c) for k,c in D[v].items()]),vs,M)
def mean(R,vs,n=None):
    M={}
    for m,v in R.items(): M.setdefault(m[:9],{})[(0,)*9+(m[9],)]=v
    def act(v,p):
        o,l=OPS[v]; L=[(shift(p,k,c) if n is None or not k[9] else shift(p,k[:9]+(0,),c*n)) for k,c in o]+[low(p,y,k,c) for y,k,c in l]; return tree(L)
    return run(act,vs,M)
def subst(Q,T,vs):
    M={}
    for m,v in Q.items(): M.setdefault(m[:9],{})[(0,)*9+(m[9],)]=v
    return run(lambda v,p:tree([shift(p,k,c) for k,c in T[v].items()]),vs,M)
def rep(nm):
    print('%-46s cells %9d merges %9d traversals %8d largest list %6d'%(nm,CNT['cell'],CNT['merge'],CNT['trav'],PEAK[0]),flush=True); r=CNT['cell']+CNT['merge']; CNT.clear(); PEAK[0]=0; return r
def grade(m): return (m[0]+2*m[3]+m[4]+m[5],m[1]+m[4]+2*m[6]+m[7],m[2]+m[5]+m[7]+2*m[8])
if __name__=='__main__':
    # calibration f3h, d=5
    L=[[1,0,0],[0,1,0],[0,0,1],[1,0,0],[1,1,0],[1,0,1],[1,1,0],[1,0,1],[0,1,1]]; e=[0,0,0,1,1,1,0,0,0]
    import glob
    fs=[f.split('/')[-1] for f in subprocess.run(['git','-C',__import__('os').environ['QED_ROOT'],'ls-tree','--name-only',REV+':QED/ThreeLoopE'],capture_output=True,text=True).stdout.split() if re.match(r'SetECertF3hData|SetETraceCompletion',f)]
    T=table(fs,'f3hTarget')+table(fs,'f3hScalelessCompletion'); n=5; print('f3h labels',len(T))
    D=[den(v,x) for v,x in zip(L,e)]; R=expand(T,[1,1,1,4,2,2,0,0,0],D,[5,8,4,3,6,1,2,0,7],n); a=rep('f3h expand d=5'); Qh=mean(R,[6,2,8,5,7,3,0,1,4],n); a+=rep('f3h mean d=5')
    v=lambda *i:E_(*i); hB=[{v(5):1},{v(1):1,v(1,5):-1},{v(3):1,v(3,5):-1},{v(4):1},{v(1,4):-1},{v(3,4):-1},{v(0):1,v(1,1,4):1},{v(1,3,4):1},{v(2):1,v(3,3,4):1}]
    Zz=subst(Qh,hB,[6,1,4,8,2,0,5,3,7]); a+=rep('f3h substitution d=5'); print('=> f3h check, one d:',a,'steps; R',len(R),'Q',len(Qh),'Z',len(Zz)); base=a
    # f3g in the loop basis k0,k1,k5 with k2 = p - k0 - k1 - k5 ... packed: line i = V'.k + w p
    T=table(['SetECertF3gData0.lean','SetECertF3gData1.lean'],'f3gTarget')+table(['SetETraceCompletionDEFG.lean'],'f3gScalelessCompletion'); nu=[1,1,1,2,3,2,2,0,0]
    for nm,sub in (('original basis',None),('linear basis (k0,k1,k0+k1+k2)',0),('affine basis (k0,k1,k0+k1+k2-p)',1)):
        Ds=[]
        for l,x in zip(fgLine,fgExt):
            if sub is None: Ds.append(den(l,x))
            else: Ds.append(den([l[0]-l[2],l[1]-l[2],l[2]],x,l[2]*sub))
        best=None
        for vs in ([4,8,7,5,6,3,1,0,2],[8,7,4,5,3,6,2,0,1],[7,8,2,4,5,6,3,1,0],[2,7,8,4,3,6,5,0,1],[5,4,2,7,8,3,6,1,0]):
            R=expand(T,nu,Ds,vs); r=CNT['cell']+CNT['merge']; CNT.clear(); PEAK[0]=0
            if best is None or r<best[0]: best=(r,vs)
        R=expand(T,nu,Ds,best[1]); rep(nm+' expand, d symbolic'); print('   order',best[1],'R: terms',len(R),'monomials',len({m[:9] for m in R}))
        if sub is None: mean(R,[8,2,6,3,7,5,4,0,1]); rep('  mean d symbolic, all at once'); mean(fixd(R,5),[8,2,6,3,7,5,4,0,1],5); rep('  mean d=5, all at once'); continue
        G={}
        for m,v_ in R.items(): G.setdefault(grade(m),{})[m]=v_
        tot=[]; big=0; out=0
        for k,Rk in G.items():
            CNT.clear(); PEAK[0]=0; Qk=mean(Rk,[8,2,6,3,7,5,4,0,1]); out+=len(Qk); tot.append((CNT['cell']+CNT['merge'],k,len(Rk),len(Qk)))
        CNT.clear(); tot.sort(reverse=True); print('  mean by multidegree, d symbolic: components',len(G),'terms of result',out,'total steps',sum(t[0] for t in tot),'largest',tot[:3],'ratio total/f3h-check %.2f'%(sum(t[0] for t in tot)/base))
