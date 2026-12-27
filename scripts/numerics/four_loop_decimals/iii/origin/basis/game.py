"""Bound for the pole order by a recursion: a state is the vector of slacks at d = 4 (cut at 1) of the
d-dependent rows except the degree row; a step along row u costs one pole if its slack is 0; the step 1 = sum c x^a/G is free.
game.py FAM WIRE [exact]"""
import sys,time,math
from fractions import Fraction
from collections import Counter
import numpy as np
from poles import P,labels
sys.setrecursionlimit(100000)
class Sec:
    def __init__(s,f):
        v,R,Q,V=f
        s.keep=[j for j in range(len(R)) if R[j][-1]!=0 and not (R[j][:-1]<0).all()]
        s.R=R[s.keep];W={tuple(int(x) for x in r) for r in V[:,s.keep]} if s.keep else set()
        s.W=sorted(W);s.full=[w for w in s.W if not any(all(a<=b for a,b in zip(z,w)) and z!=w for z in s.W)]
        n=len(s.keep);s.off=[]
        for j in range(n):
            c=[w for w in s.W if w[j]>0]
            s.off.append([w for w in c if not any(all(a<=b for a,b in zip(z,w)) and z!=w for z in c)])
        # priority: many variables first; rows with u_N>0 (infrared) kept apart
        s.pr=[(int((r[:-1]!=0).sum()),int(abs(r[-1]))) for r in s.R];s.memo={}
    def step(s,x,w):return tuple(min(1,a+b) for a,b in zip(x,w))
    def val(s,x,exact):
        if min(x,default=1)>0:return 0
        if x in s.memo:return s.memo[x]
        S=[j for j,a in enumerate(x) if a<=0];best=99
        if not any(all(w[j]==0 for j in S) for w in s.full):best=max(s.val(s.step(x,w),exact) for w in s.full)
        o=sorted(S,key=lambda j:s.pr[j],reverse=True)
        for j in (o if exact else o[:1]):
            c=int(x[j]==0)
            if c>=best:continue
            b=c
            for w in s.off[j]:
                b=max(b,c+s.val(s.step(x,w),exact))
                if b>=best:break
            best=min(best,b)
            if best==0:break
        s.memo[x]=best;return best
if __name__=='__main__':
    t0=time.time();p=P(sys.argv[1]);p.minimal=True;L=labels(sys.argv[2]) if sys.argv[2]!='-' else {tuple(map(int,l.split())) for l in open('%s.in.want'%sys.argv[1]) if len(l.split())==9}
    if sys.argv[2]=='-':
        import random;random.seed(7)
        ok=[m for m in p.u.raw if p.u.raw[m] and all(c>0 for c in p.u.G(m)[1].values())]
        for _ in range(3000):
            m=random.choice(ok);n=[m>>i&1 for i in range(9)];o=[i for i in range(9) if not n[i]]
            for _ in range(random.randint(0,4)):n[random.choice([i for i in range(9) if m>>i&1])]+=1
            for _ in range(random.randint(0,4)):
                if o:n[random.choice(o)]-=1
            L.add(tuple(n))
    coarse='coarse' in sys.argv
    exact='exact' in sys.argv;C=Counter();ex={};sec={};st=set();neg=0
    cut={}
    print('labels',len(L),flush=True)
    for n in (sorted(L,key=lambda n:sum(map(abs,n))) if sys.argv[2]!='-' else L):
        m=sum(1<<i for i in range(9) if n[i]>0)
        if m not in p.u.raw or not p.u.raw[m]:C['no sector']+=1;continue
        f=p.u.facets(m)
        if f is None:C['negative coefficient']+=1;continue
        if m not in sec:sec[m]=Sec(f)
        s=sec[m];v,R,Q,V=f;s0=(R[:,:-1]@np.array([n[i] for i in v])+2*R[:,-1])[s.keep]
        off=tuple(i for i in range(9) if n[i]<0);k=tuple(-n[i] for i in off)
        if coarse and off:
            D=p.lifts(m,off);lo=[0]*len(s0)
            for b in range(len(off)):
                lo=[a+k[b]*min(Fraction(x[j],sum(B)) for B,X in D.items() if B[b] for x in X) for a,j in zip(lo,s.keep)]
            T={tuple(min(1,math.ceil(int(a)+l)) for a,l in zip(s0,lo))}
        else:T={tuple(min(1,int(a)) for a in s0+np.array(d)[s.keep]) for d in p.states(m,off,k)} if off else {tuple(min(1,int(a)) for a in s0)}
        T=[x for x in T if not any(y!=x and all(a<=b for a,b in zip(y,x)) for y in T)] if len(T)<300 else T
        b=max(s.val(x,exact) for x in T);C[b]+=1;ex.setdefault(b,n)
        if time.time()-t0>float(sys.argv[4] if len(sys.argv)>4 else 560):print('stopped');break
    print(sys.argv[1],'exact' if exact else 'fixed order',dict(C),ex,'sectors',len(sec),'states',sum(len(s.memo) for s in sec.values()),round(time.time()-t0))
