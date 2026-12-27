"""Common factors of the denominators."""
from lib import *
def coeffs_t(p):
    o={}
    for (a,b),c in p.to_dict().items(): o.setdefault(a,{})[(0,b)]=c
    return {a:X.from_dict(q) for a,q in o.items()}
def trunc(x,hi):
    v=tval(x.m); m=x.m
    for _ in range(v): m=m//t
    n=coeffs_t(x.n); mm=coeffs_t(m); out=[]; m0=mm[0]; z=R(0*one)
    for i in range(hi+v+1):
        a=R(n[i]) if i in n else z
        for j in range(i):
            if (i-j) in mm: a=a-out[j]*R(mm[i-j])
        out.append(a*R(one,m0))
    o=z
    for i,c in enumerate(out): o=o+(c*R(t**(i-v)) if i>=v else c*R(one,t**(v-i)))
    return o
def trunc_rows(D,C):
    rows=[{a:y for a,y in ((a,trunc(x,0 if a<36 else 3)) for a,x in C[i].items()) if y.n} for i in range(3)]; q=one
    for c in rows:
        for x in c.values():
            m=x.m
            while m//t*t==m: m=m//t
            q=lcm(q,m)
    return rows,q
