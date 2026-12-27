"""Helpers for the Lean text of polynomials."""
# printing helpers: polynomial dict {(ea,ed,eq,eK,eL):fmpq} -> grouped Lean text
from fractions import Fraction
V=['a','d','q','K','L']
def mono(e,names):
    out=[]
    for x,n in zip(names,e):
        if n==1: out.append(x)
        elif n>1: out.append(f'{x} ^ {n}')
    return out
def lin(D,names):  # D {exp tuple:Fraction}
    s=''
    for e,c in sorted(D.items()):
        c=Fraction(int(c.p),int(c.q)) if hasattr(c,'p') else Fraction(c)
        ms=mono(e,names); ac=abs(c)
        cs=str(ac.numerator) if ac.denominator==1 else f'{ac.numerator} / {ac.denominator}'
        if ac==1 and ms: t=' * '.join(ms)
        else: t=' * '.join([cs]+ms)
        s+= (' - ' if c<0 else ' + ' if s else '')+t if s or c<0 else t
    return s.strip().replace('- ','-',1) if s.startswith(' - ') else s
def group(D,idx,names):
    G={}
    for e,c in D.items():
        k=tuple(e[i] for i in idx); r=tuple(x for i,x in enumerate(e) if i not in idx)
        G.setdefault(k,{})[r]=c
    return G
