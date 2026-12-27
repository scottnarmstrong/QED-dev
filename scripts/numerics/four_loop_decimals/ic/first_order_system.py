"""The first-order system for the fifteen functions and the combination giving the dressed polarization."""
import json,sympy as sp,sys,pickle
from mpmath import mp,mpf,matrix,lu_solve,eig,zeta,log,pi,nstr,fsum
K,x=sp.symbols('K x'); rel=json.load(open('l_relations.json')); S=lambda e:sp.sympify(e,locals={'K':K})
# functions; s = int A(1+J)/M
old={'E[M-1]':'e','N[M-2]':'n2','N[M-1]':'n1','N[L-1]':'nl','EJ[]':'u0','EJ[M-1]':'u1','NJ[]':'v0','NJ[M-1]':'v1','FJ[M-1]':'f','QJ[L]':'ql','X':'xx','QJ[]':'q0','AJ[]':'b0'}
Fn=['jk','e','n2','n1','nl','u0','u1','v0','v1','f','ql','xx','q0','b0','s']; C=['1','j','z','jkj']   # j=2 ln2, z=7 zeta3, jkj=j*jk
def row(r):
    o={}
    def add(k,c): o[k]=sp.cancel(o.get(k,0)+c)
    for m,c in r.items():
        c=S(c)
        if m in old: add(old[m],c)
        elif m=='E0': pass
        elif m=='1[M-2]': add('1',c/4)
        elif m=='1J[M-1]': add('j',c)
        elif m=='1J2[]': add('z',c)
        elif m=='JK[M-2]': add('jk',c/4)
        elif m=='JKJ[M-1]': add('jkj',c)
        elif m in('A[M-1]','AJ[M-1]'): add('A' if m[1]=='[' else 'B',c)
        else: raise Exception(m)
    return {k:c for k,c in o.items() if c!=0}
R={old[m]:row(rel[m][0]) for m in old}; R['jk']={'1':2/(K*(K+4)),'jk':-(K+2)/(K*(K+4))}
ra,rb=row(rel['A[M-1]'][0]),row(rel['AJ[M-1]'][0]); R['s']={k:sp.cancel(ra.get(k,0)+rb.get(k,0)) for k in set(ra)|set(rb) if sp.cancel(ra.get(k,0)+rb.get(k,0))!=0}
Mn=row(rel['main'][0]); assert sp.cancel(Mn['A']-Mn['B'])==0; Mn['s']=Mn.pop('A'); Mn.pop('B')
P={k:-c/48 for k,c in Mn.items()}; q=lambda a,b=1:sp.Rational(a,b)
# P += (pi^2 - 25/8 - 4 j) G, G = (2/3)(jk-1)/K+1/9 ; pi^2 kept apart
for k,c in (('jk',q(-25,8)*q(2,3)/K),('1',q(-25,8)*(q(1,9)-q(2,3)/K)),('jkj',-4*q(2,3)/K),('j',-4*(q(1,9)-q(2,3)/K))): P[k]=sp.cancel(P.get(k,0)+c)
P={k:sp.factor(c) for k,c in P.items() if sp.cancel(c)!=0}
