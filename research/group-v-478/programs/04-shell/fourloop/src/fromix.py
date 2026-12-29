"""fromix.py IN.ix OUT.d [FIRST]: labels from an index file (number lines family mask kind extra powers name ..); kinds 0, C. Numbers FIRST, FIRST+1, .. in the order of the file; OUT.d.no maps them to the numbers of the file."""
import sys,re; sys.path.insert(0,'src')
import cand2
from cand2 import *
HS,rec,(NF,L,N,n0)=readmap('w/hosts.map'); S={}; k=int(sys.argv[3]) if len(sys.argv)>3 else 1
o=open(sys.argv[2],'w'); no=open(sys.argv[2]+'.no','w')
for l in open(sys.argv[1]):
    x=l.split(); f,m=int(x[2]),int(x[3]); H=HS[f]
    if (f,m) not in S: S[f,m]=Sec2(H,m,0) if False else Sec2(H,m)
    s=S[f,m]; one={N:1}; nu=tuple(map(int,x[6].split(',')))
    if x[4] not in ('0','C'): sys.exit('fromix.py: kind %s in line %s is not supported (only 0 and C)'%(x[4],x[0]))
    if x[4]=='0': w={s.mi[N,N]:Fr(1)}
    else:
        a,b=[[int(t) for t in re.findall(r'[+-]\d|0',v)] for v in x[7].split('.')]; assert len(a)==len(b)==L; w={}
        for i in range(L):
            for j in range(L):
                if a[i]*b[j]: q=H.ix[min(i,j),max(i,j)]; t=s.mi[min(q,N),max(q,N)]; w[t]=w.get(t,0)+Fr(a[i]*b[j])
    for e,c in s.labels(nu,w).items(): print(k,f,*e,1,0,0,c,file=o)
    print(k,x[0],file=no); k+=1
