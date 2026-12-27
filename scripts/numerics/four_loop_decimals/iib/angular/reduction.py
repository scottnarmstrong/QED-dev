"""The integration-by-parts relations between angular averages, for the graph numerators."""
import sys; sys.dont_write_bytecode=True
import pickle, itertools, random
from fractions import Fraction as F
from angular_operators import ab,A,B,C,s,t,OPS,rel,fmpq
p=(1<<61)-1
G=pickle.load(open('graphs2.pkl','rb'))
def target(g):
    o={}
    for (i,j,k),P in G[g].items():
        q=ab.constant(0)
        for e,v in P.items():
            q+=s**e[0]*t**e[1]*(C-A-B)**e[2]*(A-s)**e[3]*(B-t)**e[4]*fmpq(v.numerator,v.denominator)
        for e,co in q.terms():
            e=tuple(map(int,e)); n=(i-e[0],j-e[1],k-e[2]); d=o.setdefault(n,{}); st=(e[3],e[4]); d[st]=d.get(st,F(0))+F(int(co.p),int(co.q))
    return {n:{e:v for e,v in d.items() if v} for n,d in o.items() if any(d.values())}
def ev(d,sv,tv): 
    r=0
    for (a,b),v in d.items(): v=F(int(v.p),int(v.q)) if hasattr(v,'p') else v; r=(r+v.numerator*pow(v.denominator,-1,p)*pow(sv,a,p)*pow(tv,b,p))%p
    return r
def weight(n):  # ordering: number of lines, dots, numerators
    pos=[x for x in n if x>0]; neg=[-x for x in n if x<0]
    return (len(pos),tuple(x>0 for x in n),sum(pos),sum(neg),n)   # higher = harder
def eliminate(rows,tgt=None):
    piv={}
    for r in rows:
        r=dict(r)
        while r:
            m=max(r,key=weight)
            if m in piv:
                f=r[m]
                for k,v in piv[m].items():
                    x=(r.get(k,0)-f*v)%p
                    if x: r[k]=x
                    else: r.pop(k,None)
            else:
                iv=pow(r[m],-1,p); piv[m]={k:v*iv%p for k,v in r.items()}; break
    return piv
def reduce(r,piv):
    r=dict(r); out={}
    while r:
        m=max(r,key=weight); f=r.pop(m)
        if m in piv:
            for k,v in piv[m].items():
                if k!=m:
                    x=(r.get(k,0)-f*v)%p
                    if x: r[k]=x
                    else: r.pop(k,None)
        else: out[m]=f
    return out
def seeds(lo,hi,maxpos,maxneg):
    for n in itertools.product(range(lo,hi+1),repeat=3):
        if sum(x for x in n if x>0)<=maxpos and sum(-x for x in n if x<0)<=maxneg: yield n
if __name__=='__main__':
    random.seed(1); sv,tv=random.randrange(p),random.randrange(p)
    T={g:target(g) for g in G}
    for g in ('cross','corner','ladder','self'): print(g,len(T[g]),'exp range',[(min(n[i] for n in T[g]),max(n[i] for n in T[g])) for i in range(3)])
    for args in ((-2,2,4,2),(-2,2,5,2),(-3,3,5,3),(-3,3,6,4)):
        rows=[]
        for n in seeds(*args):
            for op in OPS:
                r={m:ev(d,sv,tv) for m,d in rel(op,*n).items()}; r={k:v for k,v in r.items() if v}
                if r: rows.append(r)
        piv=eliminate(rows); print(args,len(rows),'rank',len(piv))
        for g in ('cross','corner','ladder','self'):
            print('   ',g,sorted(reduce({m:ev(d,sv,tv) for m,d in T[g].items()},piv)))
