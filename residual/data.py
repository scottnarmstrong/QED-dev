"""Parse the set (d)/(e) Lean data: families, targets, scaleless remainders. Read-only."""
import re,glob,os
R=os.path.join(os.environ['QED_ROOT'],'QED','')  # path of the QED-dev checkout
def lit(s):
    s=re.sub(r'\.negSucc\s+(\d+)',lambda m:str(-int(m[1])-1),s)
    s=re.sub(r'\.ofNat\s+(\d+)',r'\1',s)
    return eval(s.replace('\n',' '))
def block(txt,start):
    i=txt.index('[',start);d=0
    for j in range(i,len(txt)):
        d+=(txt[j]=='[')-(txt[j]==']')
        if d==0:return txt[i:j+1]
def defs(files,pat):
    out={}
    for f in files:
        t=open(f).read()
        for m in re.finditer(r'def ('+pat+r')\s*:[^=]*:=',t):
            out[m[1]]=lit(block(t,m.end()))
    return out
def family(path,name):
    t=open(path).read(); i=t.index('def '+name+' : Family')
    q=lit(block(t,t.index('quad :=',i))); c=lit(block(t,t.index('const :=',i)))
    z=lit(block(t,t.index('zeroSectors :=',i)))
    return q,c,z
SEG=[[3,4,5,6,7],[3,4,5,6,5],[3,4,5,6,7],[3,4,5,6,7],[3,4,3,5,6],[3,4,5,6,7],[3,4,5,4,6],[3,4,3,5,3],[3,4,5,6,3],[3,4,5,4,3]]
PH=[[0,1,0,2,1,2],[0,1,0,2,2,1],[0,1,2,0,1,2],[0,1,2,0,2,1],[0,1,1,2,0,2],[0,1,2,1,0,2],[0,1,2,2,0,1],[0,1,1,2,2,0],[0,1,2,1,2,0],[0,1,2,2,1,0]]
def setE(x):
    n='f3'+x; q,c,z=family(R+f'ThreeLoopE/SetECertF3{x}Family.lean',n)
    D=defs(sorted(glob.glob(R+f'ThreeLoopE/SetECertF3{x}*.lean')),n+r'Target_\d+')
    if x in 'ef':
        b=dict(e='b',f='d')[x]; t=open(R+f'ThreeLoopE/SetECertF3{x}.lean').read()
        i=t.index(f'def {n}Sigma :'); sg=lit(block(t,t.index(':=',i)))
        B=setE(b)['T']; T=[]
        for l,cc in B:            # B label = permLabel sigma (own label): b[j]=l[sg[j]]
            v=[0]*9
            for j in range(9): v[sg[j]]=l[j]
            T.append((v,cc))
        S=defs(glob.glob(R+'ThreeLoopE/SetETraceRemainder*.lean'),n+'ScalelessRemainder')[n+'ScalelessRemainder']
        return dict(name=n,quad=q,const=c,zero=z,T=T,S=S,sign=-1,sigma=sg)
    assert D and len(D)==max(int(k.split('_')[1]) for k in D)+1,(x,sorted(D))
    T=[t for k in sorted(D,key=lambda s:int(s.split('_')[1])) for t in D[k]]
    S=defs(glob.glob(R+'ThreeLoopE/SetETraceRemainder*.lean'),n+'ScalelessRemainder')[n+'ScalelessRemainder']
    return dict(name=n,quad=q,const=c,zero=z,T=T,S=S,sign=-1)  # Kira denominators = -Euclidean
def setD():
    q,c,z=family(R+'ThreeLoopD/SetDCertFamily.lean','lbl')
    D=defs(glob.glob(R+'ThreeLoopD/SetDCertFullTarget*.lean'),r'sdTarget_\d+')
    assert len(D)==max(int(k.split('_')[1]) for k in D)+1
    T=[t for k in sorted(D,key=lambda s:int(s.split('_')[1])) for t in D[k]]
    S=[([0,1,1,0,0,0,2,2,0],[-256]),([1,1,0,0,0,0,2,2,0],[-256])]
    return dict(name='setd',quad=q,const=c,zero=z,T=T,S=S,sign=1)
def merged(F):
    P={}
    for l,c in F['T']+F['S']:
        l=tuple(l)+(0,)*(9-len(l)); a=P.setdefault(l,[])
        while len(a)<len(c):a.append(0)
        for i,v in enumerate(c):a[i]+=v
    return {l:c for l,c in P.items() if any(c)}
ev=lambda c,d:sum(v*d**i for i,v in enumerate(c))
if __name__=='__main__':
    for F in [setD()]+[setE(x) for x in 'abcdefghij']:
        M=merged(F); nu=[max(0,max(l[i] for l in M)) for i in range(9)]
        M4={l:ev(c,4) for l,c in M.items() if ev(c,4)}
        nu4=[max(0,max(l[i] for l in M4)) for i in range(9)]
        o=max(sum(nu)-sum(l) for l in M)
        print(F['name'],len(F['T']),len(F['S']),'nuP',nu,'nuP(d=4)',nu4,'max order',o,'min',min(min(l) for l in M))
