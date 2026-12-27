"""The residues at 1, 4 and 16 as integer matrices with a common denominator. CentreData.lean: the lists
resOne, resFour, resSixteen are written into the text of the repository; the rest of this file is written by hand."""
from local import *
from flint import fmpz_mat
from math import lcm,gcd
import textwrap
from place import lean,output
am,ak,ae=D['am'],D['ak'],D['ae']; pts=[0,1,2,4,16]
def one(l,s):
    c=pts[l]; d=[]; R=[]
    for i in range(1,50):
        x=ak[i]
        for k in range(5):
            if k!=l: x*=(c-pts[k])**ae[i][k]
        d.append(x); assert ae[i][l]<=1
        R.append([int(ev(am[i][j],fmpq(c)).p) if j<len(am[i]) and am[i][j] and ae[i][l] else 0 for j in range(1,50)])
    L=1
    for i in range(49):
        for x in R[i]:
            if x: q=abs(d[i]); L=lcm(L,q//gcd(q,x))
    M=[[L*x//d[i] for x in R[i]] for i in range(49)]
    assert all(M[i][j]*d[i]==L*R[i][j] for i in range(49) for j in range(49))
    F=fmpz_mat(M); I=fmpz_mat([[int(i==j) for j in range(49)] for i in range(49)]); Kk=2*F+s*L*I; Z=fmpz_mat(49,49)
    pr=lambda a,b: __import__('functools').reduce(lambda x,y:x*y,[F]*a+[Kk]*b,I)
    ok=sorted((a+b,a,b) for a in range(5) for b in range(5) if pr(a,b)==Z)
    print('point',c,'L',L,'nnz',sum(x!=0 for r in M for x in r),'rows',[i+1 for i in range(49) if any(M[i])],'bits',max(abs(x) for r in M for x in r).bit_length(),'annihilate',ok[:3])
    return dict(L=L,M=M)
t=lean('CentreData.lean')
for l,s,n in ((1,1,'resOne'),(3,1,'resFour'),(4,-3,'resSixteen')):
    M=[r if any(r) else [] for r in one(l,s)['M']]
    for r in M:
        while r and r[-1]==0: r.pop()
    h='def %s : List (List ℤ) := ['%n; i=t.index(h); j=t.index('\n\n',i)
    t=t[:i]+h+'\n'+textwrap.fill(', '.join(map(str,M))+']',98,initial_indent='  ',subsequent_indent='  ',break_long_words=False,break_on_hyphens=False)+t[j:]
open(output('CentreData.lean'),'w').write(t)
print('col 0 empty for rows>0',all(not am[i] or not any(am[i][0]) for i in range(1,50)), 'last list lens',{len(am[i]) for i in range(50)})
