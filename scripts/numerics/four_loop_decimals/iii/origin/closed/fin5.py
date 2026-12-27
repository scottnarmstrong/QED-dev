# order the functions, write system.pkl
import sys; 
from blocks import *
st=pickle.load(open('st5.pkl','rb')); A=st['A']; A['G']=st['h']; C=st['C']; B=st['B']
K=[('1',0),('w.1',0),('s.1',0),('b1',0),('b2',0),('b58',0),('b16',0),('b4',0),('b17',0),('b20',1),('b54',0)]; Z=[('b37',0),('b36',0)]
assert all(not A[k] for k in K) and all(set(A[k])=={k} for k in Z)
Aq={i:{j for j in A[i] if j!=i} for i in st['L']}
order=['G']+K+Z; rest=[x for x in st['L'] if x not in order]
while rest:
    c=[x for x in rest if all(j in order for j in Aq[x])]
    if not c: # irreducible block: smallest closed set
        def clo(x):
            s={x};t=[x]
            while t:
                for j in Aq[t.pop()]:
                    if j not in s and j not in order: s.add(j);t.append(j)
            return s
        m=min((clo(x) for x in rest),key=len); c=sorted(m); print('block',c)
    order+=sorted(c,key=lambda x:(len(Aq[x]),str(x))); rest=[x for x in rest if x not in order]
nm=['G' if x=='G' else ('K%d'%(K.index(x)+1) if x in K else 'Z%d'%(Z.index(x)+1) if x in Z else '%s'%x[0] if x[1]==0 else '%s:%d'%x) for x in order]
ix={x:i for i,x in enumerate(order)}
sel={'names':nm,'n':len(order),
 'A':{(ix[i],ix[j]):x for i in order for j,x in A[i].items()},
 'B':{a:{(ix[i],ix[j]):x for i in order for (j,b),x in B[i].items() if b==a} for a in (1,2)},
 'C':{(ix[i],m,k):x for i in order for (m,k),x in C[i].items()},
 'g':{ix[j]:x for j,x in st['g'].items()},'X':st['X']}
# the finite row: X = (G - sum g_j F_j)/c
pickle.dump(sel,open('system.pkl','wb')); print(nm)
