"""firstsys.py W0_FILE: the closed systems of the two rows by a rule, without a list from a person -> row/clo.pkl, w/sol_above.txt.
Below (t < 1): everything below the target functions (w/coefv.pkl, w/link123.txt; without these files all functions of w/B1.ix).
Above (t > 1): a small closed system on which the start solutions are still independent. Forward: the blocks (functions that need each other) in the order of the number of functions below them; a block is taken with everything below it if some solution that vanishes on all taken functions does not vanish there. Backward: blocks that are not needed are left out. The result does not depend on the basis of the solutions."""
from cfg import *
import sys; sys.path.insert(0,'src'); from blk import *; from flint import arb,ctx; ctx.prec=330; n=NALL; dep=[set() for _ in range(n)]
for (i,j),(a,b) in sub_(range(n)).items():
    if a!=0: dep[i].add(j)
def clo(s):
    s=set(s); q=list(s)
    while q:
        for j in dep[q.pop()]:
            if j not in s: s.add(j); q.append(j)
    return s
f=sys.argv[1]; R=pickle.load(open(f,'rb')); assert len(R)==1 and R[0][0]==0,'solutions with a root of z'; w=R[0][1]; V=[[arb(x) for x in R[0][2][i*w:(i+1)*w]] for i in range(n)]; nz=[[abs(float(x))>1e-55 for x in r] for r in V]
if os.path.exists('w/coefv.pkl'): C=pickle.load(open('w/coefv.pkl','rb')); K={int(l.split()[0]):int(l.split()[2]) for l in open('w/link123.txt') if l[0]!='#'}; T=[K[k] for k in C if C[k]!=0]; A=clo(T)
else: T=[]; A=set(range(n))
down=[clo([i]) for i in range(n)]; same=[{j for j in down[i] if i in down[j]} for i in range(n)]; grp={}
for i in range(n): grp.setdefault(min(same[i]),same[i])
fl=lambda x:abs(float(x.mid()))
for c in range(w):
    m=arb(max(fl(V[i][c]) for i in range(n)))
    for i in range(n): V[i][c]=(V[i][c]/m).mid()
def reduce(K,rows):
    """columns K (lists over all functions): elimination on the given rows; the columns that are left vanish there. -> rank, columns left, smallest pivot, largest number below it"""
    K=[k[:] for k in K]; r=0; small=9.
    while K:
        q,a,i=max((fl(k[i]),a,i) for a,k in enumerate(K) for i in rows)
        if q<1e-30: break
        small=min(small,q); P=K.pop(a); iv=1/P[i]; r+=1
        for k in K:
            if k[i]!=0:
                g=k[i]*iv
                for x in range(n):
                    if P[x]!=0: k[x]=(k[x]-g*P[x]).mid()
                k[i]=arb(0)
        for k in K:
            m=max(fl(x) for x in k)
            if m>0:
                m=arb(m)
                for x in range(n): k[x]=(k[x]/m).mid()
    return r,K,small,max([fl(k[i]) for k in K for i in rows] or [0.])
K=[[V[i][c] for i in range(n)] for c in range(w)]; first=[]; done=set()          # forward: blocks with few functions below first; a block is taken if a solution that vanishes on everything taken so far is not zero there
for b in sorted(grp,key=lambda b:(len(down[b]),b)):
    if not K: break
    if b in done or not any(fl(k[i])>1e-30 for k in K for i in down[b]-done): continue
    r,K,small,rest=reduce(K,sorted(down[b]-done)); first.append(b); done|=down[b]
print('forward: blocks',len(first),'functions',len(done),flush=True); assert not K
K0=[[V[i][c] for i in range(n)] for c in range(w)]
for b in sorted(first,key=lambda b:-len(down[b])):          # backward: a block that is not needed is left out
    t=[x for x in first if x!=b]; U=set().union(*[down[x] for x in t]) if t else set()
    if len(U)==len(done) or not U: continue
    if reduce(K0,sorted(U))[0]==w: first=t; done=U
B=sorted(done); r,_,small,_=reduce(K0,B); assert r==w
z=f.split('W0_')[1][:-4]; pickle.dump((sorted(A),B),open('row/clo.pkl','wb')); open('w/sol_above.txt','w').write('# z = %s ; line in B1.ix (from 0), id\n'%z+''.join('%d %s\n'%(i,L[i][0]) for i in B))
print('target functions',len(T),'| system below',len(A),'entries',sum(len(dep[i]) for i in A),'| start solutions',w,'blocks',len(first),'system above',len(B),'entries',sum(len(dep[i]) for i in B),'| above inside below',set(B)<=A,'| smallest pivot %.1e'%small)
