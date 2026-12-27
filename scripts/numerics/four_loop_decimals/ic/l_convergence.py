"""The convergence conditions of the integrals over L and the order in which they are preferred."""
from l_reduction import *
DI={'1':0,'JK':0,'E':-1,'F':0,'N':-1,'Q':-2,'A':-1}; D0={'1':0,'JK':0,'E':0,'F':1,'N':1,'Q':0,'A':1}
def degs(m): 
    c,k,e=m; d=dict(e); return DI[c]-k+d.get('L',0)+d.get('M',0), D0[c]+d.get('L',0)
def conv1(m): a,b=degs(m); return a<=-2 and b>=0
def cost2(m): a,b=degs(m); return (not conv1(m), m[0] not in('1','JK'), max(a+2,0)+max(-b,0) , cost(m))
