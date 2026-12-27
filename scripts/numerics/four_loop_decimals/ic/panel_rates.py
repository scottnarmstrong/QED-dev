"""Growth rates of the system on the regular panels, from the integer system."""
import sys
from poly_tools import *
import math,pickle
G0,GV,G1,Lam=pickle.load(open('integer_systems.pkl','rb')); Fn=['jk','e','n2','n1','nl','u0','u1','v0','v1','f','ql','xx','q0','b0','s']; CO=Fn+['V','W','1','j','z']; I={f:i for i,f in enumerate(CO)}
def step(A,H,l,c):
    r=[]
    for a in l: r.append(c+A*a); c=H*a
    return r+[c]
def shift(A,H,m,l):
    r=[]; n=0
    for c in reversed(l): r=step(A,H,r,c*m**n); n+=1
    return r
d=G1[0]; N1={(I[a],I[b]):c for (a,b),c in G1[1].items()}
nn=max(len(c) for c in N1.values()); d=d+[0]*max(0,nn-len(d))   # common length
def codes(A,H,m,N=N1,d=d):
    Dc=[m*c for c in shift(A,H,m,d)]; Nc={k:[H*m**(len(d)-len(l))*c for c in shift(A,H,m,l)] for k,l in N.items()}; g=0
    for f in [Dc]+list(Nc.values()):
        for c in f: g=math.gcd(g,c)
    return g,[c//g for c in Dc],{k:[c//g for c in f] for k,f in Nc.items()}
norm1=lambda l:sum(map(abs,l))
def rates(A,H,m,s,N=N1,d=d):
    """per piece: (lead, {(i,j): m^(n-len) norm1})"""
    o=[]
    for k in range(s):
        A1=A+H*(2*k+1); sd=shift(A1,H,m,d); o.append((abs(sd[0])-norm1(sd[1:]),{q:m**(len(d)-len(l))*norm1(shift(A1,H,m,l)) for q,l in N.items()}))
    return o
def rate(w,ra): return max(sum(v*w[j] for (a,j),v in T.items() if a==i)/(w[i]*ld) for ld,T in ra for i in range(17))
