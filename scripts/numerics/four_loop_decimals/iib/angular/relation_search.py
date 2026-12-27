"""Linear algebra modulo a prime which expresses a target by relations (library)."""
import sys; sys.dont_write_bytecode=True
import reduction as red1, random, pickle
from reduction import *
import angular_coefficients as coefs; red1.weight=coefs.wt
MASTERS=[(0,0,0),(0,0,1),(0,0,2),(-1,0,1),(0,-1,1),(1,0,0),(0,1,0),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]
random.seed(11); sv,tv=random.randrange(p),random.randrange(p)
def solve(cols,tgt):
    """is tgt in span of cols + masters? returns coefficients dict index->value or None. cols: list of dict"""
    # row-reduce columns with tracking
    piv={}
    for idx,c in enumerate(cols):
        r={k:v for k,v in c.items() if k not in MASTERS}; tr={idx:1}
        while r:
            m=max(r)
            if m in piv:
                f=r[m]; pr,pt=piv[m]
                for k,v in pr.items():
                    x=(r.get(k,0)-f*v)%p
                    if x: r[k]=x
                    else: r.pop(k,None)
                for k,v in pt.items():
                    x=(tr.get(k,0)-f*v)%p
                    if x: tr[k]=x
                    else: tr.pop(k,None)
            else:
                iv=pow(r[m],-1,p); piv[m]=({k:v*iv%p for k,v in r.items()},{k:v*iv%p for k,v in tr.items()}); break
    r={k:v for k,v in tgt.items() if k not in MASTERS}; tr={}
    while r:
        m=max(r)
        if m not in piv: return None
        f=r[m]; pr,pt=piv[m]
        for k,v in pr.items():
            x=(r.get(k,0)-f*v)%p
            if x: r[k]=x
            else: r.pop(k,None)
        for k,v in pt.items():
            x=(tr.get(k,0)+f*v)%p
            if x: tr[k]=x
            else: tr.pop(k,None)
    return tr
noise=[1,2,3,4,6,8,10,14]
def minimal(g,args,tries=6):
    rels=[]
    for n in seeds(*args):
        for op in OPS:
            r=rel(op,*n)
            if r: rels.append((op,n,{k:v for k,v in ((m,ev(d,sv,tv)) for m,d in r.items()) if v}))
    tgt={m:ev(d,sv,tv) for m,d in target(g).items()}; best=None
    for tr in range(tries):
        rnd=random.Random(tr); o=list(range(len(rels)))
        o.sort(key=lambda i:(len(rels[i][2])+2*sum(abs(x) for x in rels[i][1])+rnd.random()*noise[tr%len(noise)]))
        sol=solve([rels[i][2] for i in o],tgt)
        if sol is None: return None
        use=[o[i] for i in sol]
        ch=True
        while ch:
            ch=False
            for i in sorted(use,key=lambda i:-len(rels[i][2])-rnd.random()*3):
                u=[j for j in use if j!=i]; s2=solve([rels[j][2] for j in u],tgt)
                if s2 is not None: use=[u[k] for k in s2]; ch=True; break
        if best is None or len(use)<len(best): best=use
    return [(rels[i][0],rels[i][1]) for i in best]
