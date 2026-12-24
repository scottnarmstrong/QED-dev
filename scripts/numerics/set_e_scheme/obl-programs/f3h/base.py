"""Exact numerators over Q[d]: N (bare), Ins1 = A contracted with a unit insertion, Ins2, Ins12, and G's. Own block means (dens.py); reduced traces from tokens."""
import sys,os,json
from dens import *
H=os.path.dirname(os.path.abspath(__file__))
def toks(tk,keep,used):
    """labels of a word on the 9-line geometry -> list (label, coeff in Z[d])"""
    import objs
    V,m2=objs.geom9(keep,used); N=objs.numer('p',tk,V,m2); return V,m2,N
def cf(c): return sum((int(ci)*d**i for i,ci in enumerate(c)),zero)
def save(n,p): json.dump([[[int(v) for v in e],str(c)] for e,c in p.terms()],open(H+'/gen_'+n+'.json','w'))
def load(n):
    return ctx.from_dict({tuple(e):fmpq(*map(int,(c.split('/')+['1'])[:2])) for e,c in json.load(open(H+'/gen_'+n+'.json'))})
if __name__=='__main__':
    T=target(); C_=completion(); print(len(T),len(C_))
    P=density(T,sgn=-1)+density(C_,sgn=-1); save('N',P); print('N terms (d expanded)',len(P),'monomials',len({tuple(e)[1:] for e,_ in P.terms()}))
    sw=lambda p: ctx.from_dict({(e[0],e[3],e[4],e[1],e[2],*e[5:]):c for e,c in p.terms()})
    print('symmetric',sw(P)==P); print('degrees',[max(int(e[i]) for e,_ in P.terms()) for i in range(7)])
    q,r=divmod(P,(d-1)*(d-2)); print('divisible by (d-1)(d-2):',r==0); print('(i,j)',sorted({(int(e[5]),int(e[6])) for e,_ in P.terms()}))
