"""The 29-component system over Q(u) from the samples. Writes sys29_a.pkl."""
import pickle, glob, os, sys
from ratrec import *
tag=os.environ.get('TAG','a');smp=[]
for f in sorted(glob.glob('tr_%s_[1-9].pkl'%tag)):
    smp+=pickle.load(open(f,'rb'))
R=RR([x[0] for x in smp]);M={};G={};den={};mx=0;big=0
def put(v):
    global mx,big
    x=R(v)
    if x is None:return None
    N,D=x;mx=max(mx,N.degree(),D.degree())
    for f,e in facs(D).items():den[f]=max(den.get(f,0),e)
    n,d,m=liftpair(N,D);big=max(big,m);return n,d
for i in range(29):
    for j in range(29):
        x=put([s[1][i][j] for s in smp])
        if x:M[i,j]=x
for j in range(29):
    x=put([s[2][j] for s in smp])
    if x:G[j]=x
print('samples',len(smp),'entries',len(M),'readout',len(G),'max degree',mx,'largest integer in the lifted fractions',big)
print('denominators',den);pickle.dump((M,G),open('sys29_%s.pkl'%tag,'wb'))
import sympy as sp
x=sp.symbols('u');seen=set()
for n,d in list(M.values())+list(G.values()):
    for f,e in sp.factor_list(sum(sp.Rational(c.numerator,c.denominator)*x**k for k,c in enumerate(d)))[1]:seen.add(f)
print('denominator factors over Q',seen);print('entries per row',[sum((i,j) in M for j in range(29)) for i in range(29)])
