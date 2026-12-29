"""hiddenfind.py: finds the hidden relations of a set (first half of step 7). Works in PATH_OUT/relations after relations.sh. All labels below the cut are computed in the free labels with the pivots of the full run, at one random point (h, M) modulo 2^61-1; every relation below the cut is evaluated there. Not zero = hidden relation.
Prints them with their rank (the number of independent ones); a relation that is zero for all free labels is only true with probability, so this is a search and not a proof. -> w/hidden.txt: relation, free labels with coefficient at the point"""
import json,os,subprocess,random; import numpy as np
C=json.load(open(os.environ['PATHSET'])); K=C['cut_lines']; os.chdir(os.environ['PATH_OUT'].rstrip('/')+'/relations'); P=2**61-1; rng=random.Random(5); h,M=rng.randrange(P),rng.randrange(P)
open('w/all.items','w').write('S 1\n'); open('w/all.pt','w').write('%d %d\n'%(h,M)); r=subprocess.run(['bin/grid','w/n7.poly','w/n7.lab',str(K),'w/all.items','w/all.pt','w/all','1'],env=dict(os.environ,NOHID='1',PIVF='w/pivfull.txt'),capture_output=True,text=True); assert r.returncode==0,r.stderr; print(r.stderr.strip())
X=np.fromfile('w/all',dtype=np.uint64); A={}; w={}; o=0
for l in open('w/all.ix'):
    t=l.split(); n=int(t[4]); A[int(t[1])]=(t[5:],o); o+=n
assert o==len(X); lin={}
for l in open('w/n7.lab'): a=l.split(' ',2); lin[int(a[0])]=int(a[1])
piv={int(l.split()[0]) for l in open('w/pivfull.txt')}; rc=lambda c:w.setdefault(int(c),rng.randrange(1,P)); one={m:sum(int(x)*rc(c) for c,x in zip(c_,X[p:p+len(c_)]))%P for m,(c_,p) in A.items()}
f=open('w/n7.poly'); nl,ne,nr=map(int,f.readline().split()); pw=[[pow(y,k,P) for k in range(200)] for y in (h,M)]; H=[]; nb=0
def row(l):
    t=l.split(); p=1; r=[]
    for _ in range(int(t[0])):
        m,q=int(t[p]),int(t[p+1]); p+=2; c=0
        for _ in range(q): a,b,x,y=map(int,t[p:p+4]); p+=4; c+=x*pow(y,-1,P)*pw[0][a]*pw[1][b]
        r.append((m,c%P))
    return r
for e in range(ne):
    r=row(f.readline())
    if any(lin[m]>=K for m,_ in r): continue
    nb+=1
    if sum(c*(one[m] if m in one else 0 if m in piv else rc(m)) for m,c in r)%P: H.append((e,r))
B={}; out=open('w/hidden.txt','w'); rank=0; indep=[]
for e,r in H:
    s={}
    for m,c in r:
        if m in A:
            for j,x in zip(A[m][0],X[A[m][1]:]): s[int(j)]=(s.get(int(j),0)+c*int(x))%P
        elif m not in piv: s[m]=(s.get(m,0)+c)%P
    s={j:x for j,x in s.items() if x}; out.write('%d %s\n'%(e,' '.join('%d:%d'%x for x in sorted(s.items())))); q=dict(s)
    for j,b in B.items():
        if q.get(j):
            y=q[j]
            for a,x in b.items(): q[a]=(q.get(a,0)-y*x)%P
    q={j:x for j,x in q.items() if x}
    if q: j=min(q); y=pow(q[j],-1,P); B[j]={a:x*y%P for a,x in q.items()}; indep.append(e)
print('relations below the cut',nb,'not zero',len(H),'numbers',[e for e,_ in H][:40],'; independent',len(indep),indep[:40]); print('listed in the settings and not found',sorted(set(C.get('hidden_relations',[]))-{e for e,_ in H}))
