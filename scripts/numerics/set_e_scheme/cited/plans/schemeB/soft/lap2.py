"""Two-loop on-shell Laporta mod P: I(a1,a2,b1,b2,b12) = int X1^-a1 X2^-a2 E1^-b1 E2^-b2 E12^-b12,
X_i = l_i^2 - M_i, E_i = l_i^2 - 2 l_i.p, E12 = (l1+l2)^2 - 2(l1+l2).p, p^2 = 1, generic d."""
from core import P,iv,H2
from collections import defaultdict
import itertools
DEP={0:(1,0),1:(0,1),2:(1,0),3:(0,1),4:(1,1)}   # loop-momentum combination of each propagator
def zero(k):
    v=[DEP[i] for i in range(5) if k[i]>0]
    if not v: return True
    return not any(a[0]*b[1]-a[1]*b[0] for a in v for b in v)   # span < 2
def wt(k):
    pos=[x for x in k if x>0]; neg=[-x for x in k if x<0]
    return (len(pos),sum(pos),sum(neg),tuple(x>0 for x in k),k)
class Lap:
    def __init__(s,d,M1,M2):
        s.d,s.M=d%P,(M1%P,M2%P); s.rows={}
    # dot products as linear combos: list of (shift vector over 5 indices (as 'multiply by prop'), coef); const has shift None
    def dots(s):
        M1,M2=s.M; h=H2
        # multiply by prop i == index i decreases by 1
        e=lambda i:tuple(-1 if j==i else 0 for j in range(5)); c0=(0,)*5
        L11=[(e(0),1),(c0,M1)]; L22=[(e(1),1),(c0,M2)]
        L1p=[(e(0),h),(c0,M1*h%P),(e(2),P-h)]; L2p=[(e(1),h),(c0,M2*h%P),(e(3),P-h)]
        L12=[(e(4),h),(e(2),P-h),(e(3),P-h)]
        D={('1','1'):L11,('2','2'):L22,('1','p'):L1p,('2','p'):L2p,('1','2'):L12,('p','p'):[(c0,1)]}
        for (a,b),v in list(D.items()): D[(b,a)]=v
        return D
    def ibp(s,k,i,v):
        """d/dl_i . (v * integrand), i in '12', v in '12p'"""
        D=s.dots(); r=defaultdict(int); a1,a2,b1,b2,b12=k
        def add(lst,coef,inc):   # coef * (lst) * integrand with index inc raised by 1
            for sh,c in lst:
                kk=list(k); kk[inc]+=1
                kk=tuple(x+y for x,y in zip(kk,sh)); r[kk]=(r[kk]+coef*c)%P
        def addp(lst,coef):
            for sh,c in lst:
                kk=tuple(x+y for x,y in zip(k,sh)); r[kk]=(r[kk]+coef*c)%P
        if v==i: r[k]=(r[k]+s.d)%P
        if i=='1':
            add(D['1',v],-2*a1,0)
            add(D['1',v],-2*b1,2); add(D['p',v],2*b1,2)
            add(D['1',v],-2*b12,4); add(D['2',v],-2*b12,4); add(D['p',v],2*b12,4)
        else:
            add(D['2',v],-2*a2,1)
            add(D['2',v],-2*b2,3); add(D['p',v],2*b2,3)
            add(D['1',v],-2*b12,4); add(D['2',v],-2*b12,4); add(D['p',v],2*b12,4)
        return {q:c for q,c in r.items() if c and not zero(q)}
    def red(s,eq):
        eq={q:c for q,c in eq.items() if c and not zero(q)}
        while True:
            c=[q for q in eq if q in s.rows]
            if not c: return eq
            q=max(c,key=wt); f=eq.pop(q)
            for a,b in s.rows[q].items():
                w=(eq.get(a,0)+f*b)%P
                if w: eq[a]=w
                else: eq.pop(a,None)
    def add(s,eq):
        eq=s.red(eq)
        if not eq: return
        q=max(eq,key=wt); f=iv(P-eq.pop(q)); s.rows[q]={a:b*f%P for a,b in eq.items()}
        # back-substitution not needed for reduction by repeated red
    def build(s,R,S,sectors=None):
        seeds=[]
        for k in itertools.product(range(-S,R+2),repeat=5):
            if zero(k): continue
            pos=sum(x-1 for x in k if x>0); neg=sum(-x for x in k if x<=0)
            if pos<=R-1 and neg<=S: seeds.append(k)
        seeds.sort(key=wt)
        for k in seeds:
            for i in '12':
                for v in '12p': s.add(s.ibp(k,i,v))
        return len(seeds)
