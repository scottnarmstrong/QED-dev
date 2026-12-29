"""blk.py: the matrix of the full system over Q, with the factors of its denominators from w/factors.json (num/frommat.py)"""
import json,pickle,sys; from carry import *
AQ=pickle.load(open('w/AQ.pkl','rb')); L=[l.split() for l in open('w/B1.ix')]; GR=[int(l.split()[0]) for l in open('w/growth.txt') if l[0]!='#']; assert len(GR)==len(L)
FAC=[fmpq_poly(f)/f[-1] for f in json.load(open('w/factors.json'))]
def entry(k):
    cs,d=AQ[k]; b=P1
    for t in d: b=b*FAC[t]
    return red(fmpq_poly([fmpq(p,q) for p,q in cs]),b)
def sub_(ix): return {(a,b):entry((i,j)) for a,i in enumerate(ix) for b,j in enumerate(ix) if (i,j) in AQ}
