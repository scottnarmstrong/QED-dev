"""Writes the rows of the three systems in s as text (rows.txt)."""
import sys,os; sys.dont_write_bytecode=True
A='@W@/id/ibp3'; os.chdir(A); sys.path.insert(0,A)
from system import *
out=open('@W@/id/dec/rows.txt','w')
def poly(x):
    t=x.to_dict(); return '%d '%len(t)+' '.join('%d %d %d'%(a,n,int(c)) for (a,n),c in t.items())
for L in (1,2,3):
    g,B,F=ds(L); bl=blocks(B)+[[None]]; ids=[i for b in bl for i in b]; ix={i:k for k,i in enumerate(ids)}
    print('L',L,len(ids),len(bl),file=out)
    for b in bl: print('block',len(b),*[ix[i] for i in b],file=out)
    for i in ids:
        r,h=B[i]; r={j:x for j,x in r.items() if x!=0}
        print('row',ix[i],desc(i).replace(' ','_') if i else 'trace',g[i][0],g[i][1],len(r),file=out); print(poly(h),file=out)
        for j,x in r.items(): print(ix[j],poly(x),file=out)
        if i and g[i][1]==0:
            r,h=F[i]; print('init',len(r),poly(triples(h)),file=out)
            for j,x in r.items(): print(j[0],poly(triples(x)),file=out)
        else: print('init 0',file=out)
    print(L,'masters',len(ids)-1,'blocks',[len(b) for b in bl[:-1]],'entries',sum(len(B[i][0]) for i in ids if i),file=sys.stderr)
    print('  deg s of rows',[max([max(m[1] for m in x.monoms()) for x in list(B[i][0].values())+[B[i][1]] if x!=0]) for i in ids],file=sys.stderr)
