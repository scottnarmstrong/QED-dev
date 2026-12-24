"""coefficients of the soft letters extracted by the trace, compared with 16*F(hard) and 4 (after extraction)."""
from ev import *; import random,collections
D1=load('S_1.txt')
def F1(a,b): return sum(t for t,_ in terms(D1,0,[a],[b]))   # projective one-loop F2 (all at m), use monomial form instead
def poly(T,soft,keep):
    """group monomials by the soft part (counts,y,pairs of soft lines); hard part listed"""
    r=collections.defaultdict(list)
    for c,y,p,z,v in T:
        k=(tuple(c[e] for e in soft),tuple(y[e] for e in soft),tuple(q for q in p if q[0] in soft))
        r[k].append((tuple(c[e] for e in keep),tuple(y[e] for e in keep),len([q for q in p if q[0] in keep]),(z[1:] if z[0]>=0 else None),v))
    return r
print('one-loop F2:',poly(D1[4][0][4],[],[0])[((),(),())])
for f,lev,soft,hard in (('j',[0,0,1],[0,1],[2]),('g',[0,0,1,0],[0,1,3],[2]),('h',[0,0,1],[0,1],[2])):
    D=load(f'S_{f}.txt'); print(f)
    for g in D[4]:
        if g[1]==lev and g[3]==[0,0,0]:
            r=poly(g[4],soft,hard)
            for k,v in r.items():
                if k[1]==(0,)*len(soft) and not k[2] and not (f!='h' and sum(k[0])>4): print('  sign',g[0],'soft label powers',k[0],'hard',v)
