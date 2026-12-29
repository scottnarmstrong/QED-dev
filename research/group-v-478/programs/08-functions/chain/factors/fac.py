"""fac.py : factors of the denominators of all items -> fac.pkl: items {(type,id): (lines, sector, frozenset of (slice,factor,exponent), resolved)}; the latest file wins where an item is resolved better"""
import sys,pickle,os,time
from flint import nmod_poly
P=2**61-1; t0=time.time()
def rat(x,m=P,B=2**29):
    r0,r1,t0,t1=m,x%m,0,1
    while r1>B: q=r0//r1; r0,r1,t0,t1=r1,r0-q*r1,t1,t0-q*t1
    return (r1,t1) if t1>0 else (-r1,-t1)
memo=pickle.load(open('memo.pkl','rb')) if os.path.exists('memo.pkl') else {}; IT={}
def fc(k):
    if k not in memo:
        fs=[]
        for p,e in nmod_poly(list(k),P).factor()[1]: fs.append((rat(-int(p[0])*pow(int(p[1]),P-2,P)) if p.degree()==1 else ('deg',p.degree(),tuple(int(c) for c in p.coeffs())),e))
        memo[k]=tuple(fs)
    return memo[k]
for nm in sys.argv[1:]:
    D=[tuple(map(int,l.split())) for l in open(nm+'.dp')]; F={}; n=0
    for l in open(nm+'.dn'):
        a,b,c=l.split(' | '); a=a.split(); b=list(map(int,b.split())); c=list(map(int,c.split())); g=min(b[2],c[2]); k=(a[0],int(a[1])); s=(a[3] if a[0]=='L' else int(a[2])) if 0 else a[2]; lin=int(a[3])
        if k in IT and IT[k][3]>=6: continue
        if g<6: IT[k]=(lin,s,(),g); continue
        for d in (b[1],c[1]):
            if d not in F: F[d]=fc(D[d]); n+=1
        IT[k]=(lin,s,tuple((w,f,e) for w,d in ((0,b[1]),(1,c[1])) for f,e in F[d]),g)
    print(nm,'items',len(IT),'denominators',len(D),'factored',n,'%.0f s'%(time.time()-t0),flush=True)
pickle.dump(memo,open('memo.pkl','wb')); pickle.dump(IT,open('fac.pkl','wb')); import collections
print(sorted(collections.Counter((k[0],v[0],v[3]>=6) for k,v in IT.items()).items()))
