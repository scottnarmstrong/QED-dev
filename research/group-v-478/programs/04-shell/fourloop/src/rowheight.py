"""rowheight.py VALUES.bin q c OUT NPROC [SAMPLE]: for every label (rows above 139): number of functions, lowest order, bits of the common denominator and of the largest numerator of its row (value at h = c q), number of entries that could not be reconstructed"""
import sys, random; from array import array; from math import gcd; from multiprocessing import get_context; Pool=get_context("fork").Pool
sys.path.insert(0,'src'); from height import rec
fn,q,c,out,np=sys.argv[1:6]; q=int(q); c=int(c); a=array('q'); a.frombytes(open(fn,'rb').read()); nm,nt,w=a[:3]; ms=[a[3+2*i] for i in range(nm)]; p=3+2*nm; pos=[]
for _ in range(nt):
    i,n=a[p],a[p+1]
    if 139<i<900000000 and n: pos.append((i,n,p+2))
    p+=2+n*(3+w)
if len(sys.argv)>6: random.seed(1); pos=random.sample(pos,int(sys.argv[6]))
def one(x):
    i,n,s=x; D=1; L=[]; bad=0; low=99
    for t in range(n):
        o=s+t*(3+w)
        if ms[a[o]]<0: continue
        v,r=a[o+1],a[o+2]; low=min(low,v); y=rec(v,r,sum((a[o+3+k]&(2**64-1))<<64*k for k in range(w)),q)
        if y is None: bad+=1; continue
        N,E=y
        if v<0: E*=q**-v
        else: N*=q**v
        L.append((N,E)); D=D*E//gcd(D,E)
    m=max((abs(N*(D//E)).bit_length() for N,E in L),default=0); return i,n,low,D.bit_length(),m,bad
with Pool(int(np)) as P, open(out,'w') as f:
    for r in P.imap(one,pos,50): print(*r,file=f)
