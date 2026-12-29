"""dercheck.py: derivative in M of a label from the coordinates of the labels with one more dot on a massive line, when these are in w/all.res; test against the calculated derivatives of the functions of w/Btri.ix (w/d1.res)"""
import numpy as np,sys,collections
sys.path.insert(0,((__import__('os').getenv('QED_WORK') or __import__('os').getcwd()) + '/plans/v/pilot3/src'))
from numbound import readmap
HS,LL=readmap('w/hosts.map')
q=65521; a=np.fromfile('w/all.res',dtype=np.int64); n,m=int(a[0]),int(a[1]); a=a[2+m:].reshape(n,m+1); pos={int(x):i for i,x in enumerate(a[:,0])}; C=a[:,1:]
ix={}
for f in ('w/pref.d.ix','w/c0.d.ix','w/c2.d.ix'):
    for l in open(f): t=l.split(); ix[int(t[0])]=t
def nk(t):
    v=t[7].split('.') if t[4] in 'CQ' else ['1']; return (t[2],t[4],tuple(int(x) for x in t[6].split(',')),tuple(sorted(v)) if t[4]=='C' else tuple(v))
K={}
for i,t in ix.items():
    if i in pos: K.setdefault(nk(t),i)
def dot(t):
    """list of (factor, key) with d/dM label = sum factor*label"""
    h,k,nu,nm=nk(t); F=HS[int(h)]; o=[]
    for l in range(F.n0):
        if nu[l]>0 and F.lines[l][2]: v=list(nu); v[l]+=1; o.append((-nu[l],(h,k,tuple(v),nm)))
    return o
def deriv(i):
    o=dot(ix[i]); mis=[k for c,k in o if k not in K]
    return (None,mis) if mis else (sum(c*C[pos[K[k]]] for c,k in o)%q if o else np.zeros(m,dtype=np.int64),[])
if __name__=='__main__':
    print('line record',HS[0].lines[0]); B=[l.split() for l in open('w/Btri.ix')]; ok=no=0
    bb=[int(x) for x in np.fromfile('w/d1.res',dtype=np.int64)[2:2+m]]; d=np.fromfile('w/d1.res',dtype=np.int64)[2+m:].reshape(-1,m+1); dp={int(x):r for r,x in enumerate(d[:,0])}; BM=C[[pos[b] for b in bb]].astype(np.float64); bad=0
    for i,t in enumerate(B):
        v,mis=deriv(int(t[0]))
        if v is None: no+=1; continue
        ok+=1; w=np.zeros(m)
        r=d[dp[500000+i],1:].astype(np.float64); w=np.mod(r@BM,q) if m*q*q<2**53 else None; bad+=bool((w.astype(np.int64)!=v).any())
    print('derivative known from w/all.res',ok,'not',no,'; differs from the calculated one',bad)
