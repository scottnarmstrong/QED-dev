"""hidcheck.py: test of w/P2.poly at a point (h, M) that was never used: all relations are evaluated with the values of all labels; those that are not zero span the relations between the usual integrals; the rows 900001..900006 must span the same space"""
import numpy as np,random,subprocess,os,sys
P=2**61-1; rng=random.Random(int(os.environ.get('SEED','77'))); h,M=rng.randrange(P),rng.randrange(P); open('w/hd.items','w').write('S 1\n'); open('w/hd.pt','w').write('%d %d\n'%(h,M))
if 'reuse' not in sys.argv:
  r=subprocess.run(['./grid1','w/P2.poly','w/P.lab','12','w/hd.items','w/hd.pt','w/hd',os.environ.get('NT','4')],env={**{k:v for k,v in os.environ.items() if k!='COMBO'},'NOHID':'1'},capture_output=True,text=True); print(r.stderr[-300:],r.stdout[-300:]); assert r.returncode==0
X=np.fromfile('w/hd',dtype=np.uint64); A={}; o=0
for l in open('w/hd.ix'): t=l.split(); n=int(t[4]); A[int(t[1])]=(t[5:],o); o+=n
assert o==len(X); cols={int(j) for c,_ in A.values() for j in c}; print('usual integrals that occur',len(cols)); w={}; rc=lambda c:w.setdefault(int(c),rng.randrange(1,P)); one={m:sum(int(x)*rc(c) for c,x in zip(c_,X[p:p+len(c_)]))%P for m,(c_,p) in A.items()}
f=open('w/P2.poly'); nl,ne,nr=map(int,f.readline().split()); ids=[int(x) for x in open('w/P.rows')]; pw=[[pow(y,k,P) for k in range(8)] for y in (h,M)]; iv={}
def row(l):
    t=l.split(); p=1; r=[]
    for _ in range(int(t[0])):
        m,q=int(t[p]),int(t[p+1]); p+=2; c=0
        for _ in range(q):
            a,b,x,y=map(int,t[p:p+4]); p+=4
            if y not in iv: iv[y]=pow(y,-1,P)
            c+=x*iv[y]*pw[0][a]*pw[1][b]
        r.append((m,c%P))
    return r
full={i for i in range(ne+nr) if i>=ne and 900000<ids[i-ne]<900007}; H=[]; G=[]; lost=set()
for e in range(ne+nr):
    l=f.readline()
    if e>=ne and e not in full: continue
    r=row(l)
    for m,_ in r:
        if m not in A: lost.add(m)
    if e in full: G.append((ids[e-ne],r))
    elif sum(c*(one[m] if m in one else rc(m) if m in cols else 0) for m,c in r)%P: H.append((e,r))
def vec(r):
    s={}
    for m,c in r:
        for j,x in (zip(A[m][0],X[A[m][1]:]) if m in A else [(m,1)] if m in cols else []): s[int(j)]=(s.get(int(j),0)+c*int(x))%P
    return {j:x for j,x in s.items() if x}
def reduce_(q,B):
    for j,b in B.items():
        y=q.get(j)
        if y:
            for a,x in b.items(): q[a]=(q.get(a,0)-y*x)%P
    return {j:x for j,x in q.items() if x}
def basis(L):
    B={}
    for r in L:
        q=reduce_(vec(r),B)
        if q: j=min(q); y=pow(q[j],-1,P); B[j]={a:x*y%P for a,x in q.items()}
    return B
B=basis([r for e,r in H]); print('relations',ne,'not zero',len(H),'rank',len(B),'; labels without value',len(lost)); BG=basis([r for i,r in G]); print('rank of the six rows',len(BG))
for i,r in G: v=vec(r); print(i,'entries in usual integrals',len(v),'in the space of the relations:',not reduce_(dict(v),B))
print('without value: usual integrals',len(lost&cols),', zero',len(lost-cols)); print('usual integrals in the six rows',sorted({j for i,r in G for j in vec(r)}).__len__())
import subprocess as sp
for i in (900002,900005):
    l=sp.run(['sed','-n','%dp'%(2+ne+ids.index(i)),'w/P.poly'],capture_output=True,text=True).stdout; print('control: old row',i,'in the space:',not reduce_(vec(row(l)),B))
us={int(x) for i,r in G for x in vec(r)}; print('done')
