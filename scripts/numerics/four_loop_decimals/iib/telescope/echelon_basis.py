"""Echelon basis of the module as rational functions of u."""
import os
from module_basis import *
from ratrec import *
import random
random.seed(7);us=[random.randrange(p) for _ in range(70)];S=[]
for u in us:
    m,rk=module(u,T=18);S.append([[int(m[i,j]) for j in range(len(keys))] for i in range(15)])
R=RR(us);out=[];nm=lambda k:'%d:%s%d%s'%(k[0],k[1][0],k[1][1],"'"*k[1][2])
for i in range(15):
    d={}
    for j,k in enumerate(keys):
        x=R([S[a][i][j] for a in range(len(us))])
        if x:
            d[k]=([int(c) for c in x[0]],[int(c) for c in x[1]])
            if x[0].degree()+x[1].degree()>0:print(i,nm(k),'num',[str(lift(c)) for c in x[0]],'den',facs(x[1]))
            else:print(i,nm(k),1)
    out.append(d)
pickle.dump((keys,out),open('tele6_%s.pkl'%os.environ.get('TAG','a'),'wb'))
