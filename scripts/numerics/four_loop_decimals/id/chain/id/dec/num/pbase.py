"""Lists of the system and geometry of the panels."""
import store,math; from fractions import Fraction as Fr
N_,names,g_,Dl,Nm=store.load(open('@W@/id/dec/num/sysy.json','r')); n=N_; Nl=dict(Nm)
PANELS=[(Fr(1,32),Fr(1,16)),(Fr(1,16),Fr(1,8)),(Fr(1,8),Fr(1,4)),(Fr(1,4),Fr(1,2)),(Fr(1,2),Fr(3,4))]+[(1-Fr(1,2**k),1-Fr(1,2**(k+1))) for k in range(2,8)]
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
