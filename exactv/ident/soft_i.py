"""why the control 'C without the derivative in s2' is accepted: each top part vanishes at the soft point (s1=c11=c12=c13=0), for free s2,s3,c22,c23,c33"""
from lnum_i import *
N=load_i(); comp=lambda P,w,k:M.from_dict({e:c for e,c in P.to_dict().items() if sum(int(e[i]) for i in w)==k}); NP=comp(N,(6,7,8),4)
sp=lambda P:P.compose(zero,X[1],X[2],zero,zero,zero,X[6],X[7],X[8],X[9],ctx=M)
for n,P in dict(one=N,a=comp(N,(8,),3),b=comp(N,(6,),3),p=NP,pa=comp(NP,(8,),3),pb=comp(NP,(6,),3)).items(): print(n,'n(soft)',len(sp(P)),'terms; d/ds2',len(sp(P.derivative(1))),'; d/ds3',len(sp(P.derivative(2))),'; d/ds1',len(sp(P.derivative(0))),'; d/dc11',len(sp(P.derivative(3))),'; d/dc12',len(sp(P.derivative(4))),'; soft order <=1 terms only from these')
