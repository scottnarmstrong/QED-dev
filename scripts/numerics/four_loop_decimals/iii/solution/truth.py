"""The true values U(1) at T = 40 (51 functions, with K) and T = 3/8 (50 functions) from chain.pkl; K(40) with integral.py. Written to truth.pkl."""
import pickle
from integral import *
st=lambda M:[x.mid().str(220,radius=False) for x in M]
a=mat(C['a']); V575,V9,V23,V40,V38=[mat(C[x]) for x in ('V575','V9','V23','V40','V38')]
k1=kstep(4,fmpq(23,4),fmpq(23,4),V575,None); k2=kstep(fmpq(59,8),fmpq(23,4),9,V575,k1); k3=kstep(16,9,23,V9,k2); k4=kstep(fmpq(63,2),23,40,V23,k3)
K40=sum((k4[0,j]*a[j,0] for j in range(25)),arb(0)); print('K(40)',K40.str(60,radius=False)); u=(V40*a).entries(); z=(V38*a).entries()
pickle.dump(dict(inf=st(u+[K40]),zero=st(z)),open(STORE+'truth.pkl','wb')); print(len(u),len(z),'G(40)',u[0].str(20),'G(3/8)',z[0].str(20))
