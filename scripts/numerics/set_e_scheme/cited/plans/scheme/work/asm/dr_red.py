"""Exact DR reduction (massless photons, on-shell p^2=-1 Euclid) of the two-loop labels k1^2,k2^2,D1,D12,D2 at rational d. Own small Laporta."""
from fractions import Fraction as Q
import itertools,sys
from flint import fmpq
# P0=k1^2, P1=k2^2, P2=D1=k1^2-2pk1, P3=D12=(k1+k2)^2-2p(k1+k2), P4=D2=k2^2-2pk2 ; p^2 = 1 bookkeeping with E=(k-p)^2+1 -> k^2-2p.k (p.p=-1 Euclid)
# scalar products as linear forms in P (index 5 = constant)
def L(**k): 
    v=[Q(0)]*6
    for a,b in k.items(): v[int(a[1])]=Q(b)
    return v
h=Q(1,2)
k11=L(P0=1);k22=L(P1=1);pk1=[(a-b)*h for a,b in zip(L(P0=1),L(P2=1))];pk2=[(a-b)*h for a,b in zip(L(P1=1),L(P4=1))]
k12=[ (x-y-z)*h for x,y,z in zip(L(P3=1),L(P2=1),L(P4=1))]     # D12 = D1+D2+2k1k2
pp=L(P5=-1)
sp={('1','1'):k11,('2','2'):k22,('1','2'):k12,('2','1'):k12,('1','p'):pk1,('p','1'):pk1,('2','p'):pk2,('p','2'):pk2,('p','p'):pp}
# gradient of P_a wrt k_i : combination of vectors
grad={(0,'1'):{'1':2},(0,'2'):{},(1,'1'):{},(1,'2'):{'2':2},(2,'1'):{'1':2,'p':-2},(2,'2'):{},(3,'1'):{'1':2,'2':2,'p':-2},(3,'2'):{'1':2,'2':2,'p':-2},(4,'1'):{},(4,'2'):{'2':2,'p':-2}}
def ibps(n,d):
    for i in '12':
        for v in '12p':
            eq={}
            def add(l,c):
                if c: eq[l]=eq.get(l,0)+c
            if v==i: add(n,d)
            for a in range(5):
                if n[a]==0: continue
                form=[Q(0)]*6
                for w,c in grad[a,i].items(): form=[x+c*y for x,y in zip(form,sp[v,w])]
                for b in range(6):
                    if form[b]:
                        l=list(n); l[a]+=1
                        if b<5: l[b]-=1
                        add(tuple(l),-n[a]*form[b])
            yield {l:c for l,c in eq.items() if c and not zero(l)}
def zero(l):
    # scaleless: need the massive electron lines to carry both loops
    e=[l[2]>0,l[3]>0,l[4]>0]; ph=[l[0]>0,l[1]>0]
    if sum(e)==0: return True
    if sum(e)==1:   # one massive line: need the sunset with both photons if D12; if only D1 (or D2) the other loop is scaleless
        return not (e[1] and ph[0] and ph[1])
    return False
def key(l): return (sum(x>0 for x in l),sum(x for x in l if x>0)-sum(x for x in l if x<0),-sum(x for x in l if x<0),tuple(l))
def reduce(targets,d,R=None,S=None,verbose=0):
    d=Q(d); tm=[t for t in targets if not zero(t)]
    rmax=max(sum(x for x in l if x>0) for l in tm); smax=max(-sum(x for x in l if x<0) for l in tm)
    R=R or rmax; S=S if S is not None else smax; F=lambda c:fmpq(c.numerator,c.denominator)
    seeds=[]
    for l in itertools.product(range(-S,R+1),repeat=5):
        r=sum(x for x in l if x>0); s=-sum(x for x in l if x<0)
        if r<=R and s<=S and not zero(l) and max(l)<=5: seeds.append(l)
    seeds.sort(key=key); rows={}
    if verbose: print('seeds',len(seeds),flush=True)
    def norm(eq):
        import heapq
        while eq:
            m=max(eq,key=key)
            if m in rows:
                c=eq.pop(m)
                for l,x in rows[m].items():
                    y=eq.get(l,0)+c*x
                    if y: eq[l]=y
                    else: eq.pop(l,None)
            else: return m,eq
        return None,None
    for n in seeds:
        for q in ibps(n,d):
            m,eq=norm({l:F(c) for l,c in q.items()})
            if m is None: continue
            c=eq.pop(m); rows[m]={l:-x/c for l,x in eq.items()}
    full={}
    def red(l):
        if zero(l): return {}
        if l in full: return full[l]
        if l not in rows: full[l]={l:fmpq(1)}; return full[l]
        r={}
        for k_,x in rows[l].items():
            for a,b in red(k_).items():
                y=r.get(a,0)+x*b
                if y: r[a]=y
                else: r.pop(a,None)
        full[l]=r; return r
    sys.setrecursionlimit(100000)
    return {t:red(t) for t in targets}
if __name__=='__main__':
    T=[(1,1,2,2,0),(1,1,3,1,0),(1,1,1,2,1),(1,1,1,1,2),(1,1,2,1,1),(0,0,2,2,1),(0,0,2,1,2),(0,0,1,1,1),(0,0,2,1,1)]
    import time; t0=time.time(); r=reduce(T,Q(399,100),verbose=1)
    for t,v in r.items(): print(t,v)
    print(time.time()-t0)
