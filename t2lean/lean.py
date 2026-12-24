"""own parser of the Lean set (e) data (read-only copy in repo/)."""
import re,glob,os
R=os.path.dirname(os.path.abspath(__file__))+'/repo/QED/ThreeLoopE/'
def lit(s):
    s=re.sub(r'\.negSucc\s+(\d+)',lambda m:str(-int(m[1])-1),s); s=re.sub(r'\.ofNat\s+(\d+)',r'\1',s)
    s=re.sub(r'\(\s*(-?\d+)\s*:\s*ℤ\s*\)',r'\1',s)
    return eval(s.replace('\n',' '))
def block(t,i):
    i=t.index('[',i);d=0
    for j in range(i,len(t)):
        d+=(t[j]=='[')-(t[j]==']')
        if d==0: return t[i:j+1]
def defs(files,pat):
    out={}
    for f in files:
        t=open(f).read()
        for m in re.finditer(r'def ('+pat+r')\s*:[^=]*:=',t): out[m[1]]=lit(block(t,m.end()))
    return out
def family(x):
    n='f3'+x; t=open(R+f'SetECertF3{x}Family.lean').read(); i=t.index('def '+n+' : Family')
    Q=lit(block(t,t.index('quad :=',i))); C=lit(block(t,t.index('const :=',i)))
    U=[]
    for q in Q:   # rank one: q = u u^T
        a=next(k for k in range(4) if q[k][k]); u=[q[a][k] for k in range(4)]
        assert all(q[r][s]*q[a][a]==u[r]*u[s] for r in range(4) for s in range(4)),q
        U.append(u)
    return U,C
def targets(x):
    n='f3'+x
    if x in 'ef':
        b=dict(e='b',f='d')[x]; t=open(R+f'SetECertF3{x}.lean').read(); i=t.index(f'def {n}Sigma :'); sg=lit(block(t,t.index(':=',i)))
        T=[]
        for l,c in targets(b)[0]:
            v=[0]*9
            for j in range(9): v[sg[j]]=l[j]
            T.append((v,c))
    else:
        D=defs(sorted(glob.glob(R+f'SetECertF3{x}*.lean')),n+r'Target_\d+'); T=[t for k in sorted(D,key=lambda s:int(s.split('_')[1])) for t in D[k]]
    S=defs(glob.glob(R+'SetETraceRemainder*.lean'),n+'ScalelessRemainder')[n+'ScalelessRemainder']
    return T,S
def merged(x):
    T,S=targets(x); P={}
    for l,c in T+S:
        l=tuple(l); a=P.setdefault(l,[])
        while len(a)<len(c): a.append(0)
        for i,v in enumerate(c): a[i]+=v
    return {l:c for l,c in P.items() if any(c)}
if __name__=='__main__':
    for x in 'bgjh':
        U,C=family(x); M=merged(x); nu=[max(0,max(l[i] for l in M)) for i in range(9)]; mn=[min(l[i] for l in M) for i in range(9)]
        print(x,U,C,'labels',len(M),'nu',nu,'min',mn)
