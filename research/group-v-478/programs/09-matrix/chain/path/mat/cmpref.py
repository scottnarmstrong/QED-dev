"""cmpref.py M.pkl REF.npy q num den : the matrix over Q at M = num/den modulo q against a reference matrix, every entry and every zero"""
import sys,pickle,collections,numpy as np
A=pickle.load(open(sys.argv[1],'rb')); R=np.load(sys.argv[2]); q,a,b=map(int,sys.argv[3:6]); M=a*pow(b,-1,q)%q; c=collections.Counter(); B=np.zeros(R.shape,dtype=np.int64); acc=[]
ev=lambda l:__import__('functools').reduce(lambda s,x:(s*M+x)%q,reversed(l),0)
for (i,j),(n,d) in A.items():
    x,y=ev(n),ev(d)
    if y==0: c['denominator zero modulo q']+=1; B[i,j]=-1; continue
    B[i,j]=x*pow(y,-1,q)%q
    if B[i,j]==0: acc.append((i,j,'numerator degree',len(n)-1,'exact value at this M is zero' if sum(v*a**k*b**(len(n)-1-k) for k,v in enumerate(n))==0 else 'whole number divisible by q, not zero'))
D=(B!=R%q)&(B>=0); print('entries over Q',len(A),'places',R.size,'different places',int(D.sum()),dict(c),'zero modulo q in our matrix:',acc,'nonzero in the reference',int((R!=0).sum())); print('where different',[tuple(map(int,x)) for x in zip(*D.nonzero())][:10]); sys.exit(bool(D.sum()))
