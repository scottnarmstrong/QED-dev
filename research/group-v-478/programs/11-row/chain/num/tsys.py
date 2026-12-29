"""tsys.py: the systems sys_354b, sys_142a (variable z) in t = 1 - z -> row/trial/sys_354.json, sys_142.json, with the changes of functions in t"""
from cfg import *
import json,pickle; from math import gcd; from fractions import Fraction as Fr
from flint import fmpz_poly,fmpq_poly,fmpq
Y=fmpz_poly([1,-1])
for nm,o in ((NB+'z',NB),(NA+'z',NA)):
    S=json.load(open('row/sys_%s.json'%nm)); N=S['N']; c=lambda p:fmpz_poly([int(x) for x in p])(Y); E=[c(q['e'][0]) for q in S['cols']]; M=[[(i,-c(p[0])) for i,p in q['ent']] for q in S['cols']]; g=[0]*N
    for i in range(N):
        for x in E[i].coeffs(): g[i]=gcd(g[i],int(x))
    for q in M:
        for i,p in q:
            for x in p.coeffs(): g[i]=gcd(g[i],int(x))
    st=lambda p,k:[str(int(x)//k) for x in p.coeffs()]
    cols=[dict(e=[st(E[j],g[j])],ent=[[i,[st(p,g[i])]] for i,p in M[j]]) for j in range(N)]
    bits=lambda C:max(abs(int(x)).bit_length() for q in C for p in [q['e'][0]]+[r[0] for _,r in q['ent']] for x in p); h=pickle.load(open('row/hsys_%s.pkl'%nm,'rb')); Z=fmpq_poly([1,-1])
    hist=[(p,{i:[str(x) for x in fmpq_poly([fmpq(Fr(y).numerator,Fr(y).denominator) for y in a])(Z).coeffs()] for i,a in al.items()}) for f,p,al in h['hist'] if al]
    json.dump(dict(N=N,K=1,o=[0]*N,cols=cols,ix=h['ix'],hist=hist),open('row/trial/sys_%s.json'%o,'w')); print(o,'common factors not 1:',sum(abs(x)!=1 for x in g),'bits z',bits(S['cols']),'bits t',bits(cols),'degree e',max(len(q['e'][0]) for q in cols)-1)
