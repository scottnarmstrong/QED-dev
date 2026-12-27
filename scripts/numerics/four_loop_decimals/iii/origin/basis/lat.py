from asm import *
import sys
def rows(D,ext,T,fams=('a0','a1','c0','c1')):
    F={}
    out=[]
    for t in fams:
        for l in open('f'+t+ext):
            if l.startswith('W'):
                w,d=parse(l); F[t,tuple(map(int,w[1:].split(',')))]=d
    return F
def low(x): return x.v
def hermite(R,N):
    """R: list of dict index->X. basis of the lattice over the local ring, as echelon rows; pivots of least valuation"""
    R=[dict((k,e) for k,e in r.items() if e.u) for r in R]; R=[r for r in R if r]; B=[]
    while R:
        # choose column order: from high sectors to low; the pivot with least valuation in the first occupied column
        c=min(min(r) for r in R); cand=[r for r in R if c in r]; p=min(cand,key=lambda r:r[c].v); rest=[r for r in R if r is not p]
        iv=p[c].inv(); new=[]
        for r in rest:
            if c in r:
                f=-(r[c]*iv); r=dict(r); r.pop(c)
                for k,e in p.items():
                    if k!=c: r[k]=r[k]+f*e if k in r else f*e
                r={k:e for k,e in r.items() if e.u}
            if r: new.append(r)
        B.append((c,p)); R=new
    return B
def coords(v,B):
    """coordinates in the basis"""
    v=dict(v); o=[]
    for c,p in B:
        if c in v and v[c].u:
            f=v[c]*p[c].inv(); o.append(f); v.pop(c)
            for k,e in p.items():
                if k!=c: v[k]=v[k]+(-(f*e)) if k in v else -(f*e)
        else: o.append(Z)
    assert not any(e.u for e in v.values()),[ (k,e.v,e.a) for k,e in v.items() if e.u]
    return o
def lin_global(conv,t,d):
    o={}
    for m,c in d.items():
        for g,e in conv(t,m).items(): o[g]=o[g]+c*e if g in o else c*e
    return o
