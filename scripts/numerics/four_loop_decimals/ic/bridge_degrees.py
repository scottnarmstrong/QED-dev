"""Solves the system on a given support of monomials."""
from bridge_system import *
import bridge_system as ed4
def solsup(sup,K,L):
    mons=[x for x in sup if not isinstance(x,str)]
    n=len(mons)
    ed4.SL[:]=[]
    rows,rhs,er=system(mons,K,L,n+8,30)
    R=rows+[e[0] for s in (0,1,2) for e in er[s]]; H=rhs+[e[1] for s in (0,1,2) for e in er[s]]
    s,rk=solve(R,H); return s,rk,mons
