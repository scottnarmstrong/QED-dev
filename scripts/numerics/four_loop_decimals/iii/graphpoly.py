"""Graph polynomials of the sectors, for symmetries.py."""
import pickle
import sympy as sp
import paths
x=sp.symbols('x0:9'); T=sp.Symbol('T')
cache={}
def load(tag):
    if tag not in cache: cache[tag]=pickle.load(open(paths.IBP/(tag+'.uf'),'rb'))
def terms(tag,lab):
    load(tag); idm=sum(1<<i for i in range(9) if lab[i]>0); U,F=cache[tag][idm]
    sub=[i for i in range(9) if lab[i]>0]; loc={str(s):s for s in x}; loc['T']=T
    out=[]
    for w,P in (('U',U),('F',F)):
        P=sp.sympify(P,locals=loc)
        if P==0: continue
        for m,c in sp.Poly(P,*[x[i] for i in sub],domain='ZZ[T]').terms(): out.append((m,w+str(c)))
    return sub,out
