"""Polynomials of the weighted integrand in r and h. Reads algebra.json, writes table.json."""
import json
from exact_coefficients import *
def prepare():
    rv,h,z=K.gens()
    result=[]
    a,b,c=K.gens(); D=4*a*b-(c-a-b)**2; U=D+a*b*c
    for n,R in enumerate(read()[1:]):
        for j in range(3):
            row=[]
            for i,t in enumerate(swap(R,[(j+i)%3 for i in range(3)])):
                p=t.n
                # common divisor abc D² U². Also multiply beta terms by s_i and const by abc.
                fac= a*b*c*D**2*U**2*[one,a,b,c,a*b*c][i]
                p=p*(fac/t.d)
                T={}
                for m,k in p.terms():
                    T.setdefault(int(sum(m)),{})[m]=k
                A=[]
                for d,terms in sorted(T.items()):
                    p0=K.from_dict(terms).compose(rv**2,one,one+rv*h)
                    A.append((d,p0))
                row.append([(d,[[int(i),int(j),int(v.p),int(v.q)] for (i,j,_),v in p.terms()]) for d,p in A])
            result.append(row)
    json.dump(result,open('table.json','w'))
if __name__=='__main__':prepare()
