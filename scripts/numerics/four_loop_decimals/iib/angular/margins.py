"""The graph numerators, with the self-energy numerator integrated by parts."""
import pickle, itertools
from fractions import Fraction as F
import sympy as sp
S=sp.symbols('s t c X Y'); s,t,c,X,Y=S
def load():
    G=pickle.load(open('graphs2.pkl','rb')); o={}
    for g in ('ladder','self','cross','corner'):
        o[g]={k:sp.expand(sum(sp.Rational(int(v.numerator),int(v.denominator))*s**int(e[0])*t**int(e[1])*c**int(e[2])*X**int(e[3])*Y**int(e[4]) for e,v in p.items())) for k,p in G[g].items()}
    A=s+X; q4,r4=sp.div(o['self'][4,0,1],A,X); q3,r3=sp.div(o['self'][3,0,2],A,X); assert r4==0 and r3==0
    old=o['self']; o['self']={(3,0,1):sp.expand(old[3,0,1]+q4),(2,0,2):sp.expand(q3)}
    # check: sum of quotients unchanged
    C=s+t+c+X+Y; d=sum(N/(A**i*C**k) for (i,j,k),N in old.items())-sum(N/(A**i*C**k) for (i,j,k),N in o['self'].items()); assert sp.simplify(d)==0
    return o
def regions(M):
    R=range(-M,M+1)
    seen=set()
    for (p,q) in ((0,1),(0,2),(1,2)):          # the two independent vectors, third = +-sum
        r=3-p-q
        for e1 in R:
            for e2 in R:
                for u1 in range(0,2*M+1):
                    for u2 in range(0,2*M+1):
                        n1,n2=e1+u1,e2+u2; lo=min(n1,n2)
                        ex=range(0,2*M+1) if n1==n2 else (0,)
                        for w in ex:
                            if e1==e2 or w==0 or True:
                                e=[0]*3; n=[0]*3; e[p],e[q],e[r]=e1,e2,min(e1,e2); n[p],n[q]=n1,n2; n[r]=lo+w
                                if n[r]<e[r]: continue
                                yield 4*e1+4*e2+u1+u2+w,tuple(e),tuple(n)
def worst(P,ijk,mode,regs):
    best=None
    for m in sp.Poly(P,*S).monoms():
        for meas,e,n in regs:
            if e==(0,0,0) and n==(0,0,0): continue
            sq=[2*v for v in e]
            if mode=='abs': den=[min(sq[v],n[v]) for v in range(3)]       # |A|~max(s,|X|)
            else: den=[min(sq[v],0) for v in range(3)]                    # s+1
            D=sum(max(0,-2*sq[v]) for v in (0,1))
            tot=meas+m[0]*sq[0]+m[1]*sq[1]+m[2]*(e[0]+e[1])+m[3]*n[0]+m[4]*n[1]-sum(i*d for i,d in zip(ijk,den))+D
            if mode!='abs' and max(e)>0: continue
            if mode=='abs' and max(map(abs,n))==0 and max(map(abs,e))==0: continue
            if best is None or tot<best[0]: best=(tot,m,e,n)
    return best
if __name__=='__main__':
    o=load(); regs=list(set(regions(2))); print(len(regs),'regions')
    for k,N in o['self'].items(): print('self',k,N)
    for g in o:
        for k,N in o[g].items(): print(g,k,'abs',worst(N,k,'abs',regs),' delta',worst(N,k,'delta',regs),flush=True)
