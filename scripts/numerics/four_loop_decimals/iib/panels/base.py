"""Geometry of the 14 panels in u and the integer lists of the 54-component system (from telescope/write_path_lists.py)."""
import os, pickle, math
from fractions import Fraction as Fr
C=pickle.load(open(os.environ.get('PANEL_LISTS','../telescope/lists.pkl'),'rb'));order=C['order'];n=54
Dl,Nl,El,Cl=C['D'],C['N'],C['E'],C['C']
LEFT=[(Fr(1,2**(k+1)),Fr(1,2**k)) for k in range(2,10)]; START=(Fr(1,4),Fr(5,8)); RIGHT=[(Fr(5,8),Fr(3,4))]+[(1-Fr(1,2**k),1-Fr(1,2**(k+1))) for k in range(2,6)]
PANELS=LEFT[::-1]+[START]+RIGHT          # from u small to u large
def geo(a,b,S):
    m=math.lcm(a.denominator,b.denominator,((b-a)/(2*S)).denominator);return int(a*m),int((b-a)/(2*S)*m),m
def pad(d,N): return d+[0]*max(0,max(len(c) for c in N.values())-len(d))
def step(A,H,l,c):
    r=[]
    for a in l:r.append(c+A*a);c=H*a
    return r+[c]
def shift(A,H,m,l):
    r=[]
    for n_,c in enumerate(reversed(l)):r=step(A,H,r,c*m**n_)
    return r
norm1=lambda l:sum(map(abs,l))
def codes(A,H,m,N,d):
    """(g, D, N) on t=(A+H X)/m as in matchAll; H here is H*S of the panel"""
    Dc=[m*c for c in shift(A,H,m,d)];Nc={k:[H*m**(len(d)-len(l))*c for c in shift(A,H,m,l)] for k,l in N.items()}
    g=math.gcd(*Dc,*[c for f in Nc.values() for c in f]);return g,[c//g for c in Dc],{k:[c//g for c in f] for k,f in Nc.items()}
def rates(A,H,m,S,N,d):
    o=[]
    for k in range(S):
        A1=A+H*(2*k+1);sd=shift(A1,H,m,d);o.append((abs(sd[0])-norm1(sd[1:]),{q:m**(len(d)-len(l))*norm1(shift(A1,H,m,l)) for q,l in N.items()}))
    return o
