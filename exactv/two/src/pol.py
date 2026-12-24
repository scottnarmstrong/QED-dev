"""polynomials as dictionaries (copied from at/basis.py)"""
def padd(*ps):
    r={}
    for p in ps:
        for k,c in p.items(): r[k]=r.get(k,0)+c
    return {k:c for k,c in r.items() if c}
def psc(p,c): return {k:v*c for k,v in p.items()} if c else {}
def pmul(p,q):
    r={}
    for a,c in p.items():
        for b,e in q.items(): k=tuple(x+y for x,y in zip(a,b)); r[k]=r.get(k,0)+c*e
    return {k:c for k,c in r.items() if c}
