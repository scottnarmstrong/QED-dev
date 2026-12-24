"""UV-block constants of one-loop vertex blocks: same function (up to the family symmetry) in every family?"""
from fac import *
def ratio(x,k,blk,cand,ln,nu):
    f=F_.setdefault(x,Fam(x)); M,pr,pb,rest=table(f,els(f)[k],blk,4,2); c=lowdens(cand,nu,[pr[0].get(l,0) if l is not None else 0 for l in ln]); out=[]
    for row,p_ in zip(M,pb):
        g,a,b_=blk; v=(p_[g]+p_[a]+p_[b_])%PP; r=row[0]*iv(c)%PP*pow(v,3,PP)%PP; 
        z=next(((n if n<PP//2 else n-PP,q) for q in range(1,60) for n in [r*q%PP] if min(n,PP-n)<10**5),r); out.append(z)
    print('f3'+x,k,'T/(V^-3 * lower graph) at 4 block points:',out)
for a in (('b','B',(0,3,4),'2b_all',(1,2,5,6,None),(1,1,3,2,0)),('a','A',(2,6,7),'2a_all',(0,1,3,4,5),(1,1,2,2,2)),('a','B',(0,3,4),'2a_all',(1,2,5,6,7),(1,1,2,2,2)),('i','A',(2,5,6),'2b_all',(0,1,3,4,None),(1,1,3,2,0)),('i','B',(1,4,5),'2b_all',(0,2,3,6,None),(1,1,3,2,0)),('d','A',(2,5,6),'2a_all',(0,1,3,4,7),(1,1,2,2,2))): ratio(*a)
