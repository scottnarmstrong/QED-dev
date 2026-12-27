"""Vanishing sectors of the words (zero_w.json)."""
import json
from math import gcd
from itertools import product
D=json.load(open('all.json')); SEC={S['k']:S for S in D['sectors']}; dot=lambda a,b:sum(x*y for x,y in zip(a,b)); out=[]; cnt={}; naive=0
def rank(A):
    from fractions import Fraction as Fr
    A=[[Fr(x) for x in r] for r in A]; r=0
    for c in range(3):
        q=next((i for i in range(r,len(A)) if A[i][c]),None)
        if q is None: continue
        A[r],A[q]=A[q],A[r]
        for i in range(len(A)):
            if i!=r: f=A[i][c]/A[r][c]; A[i]=[x-f*y for x,y in zip(A[i],A[r])]
        r+=1
    return r
def det(A): return A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])-A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])+A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0])
from itertools import combinations
for r,(k,I,t,v) in enumerate(D['routes']):
    if v is not None: continue
    L=SEC[k]['lines']; full=any(det([L[a][1][:3] for a in c]) for c in combinations(I,3)); hit=None
    WS=sorted((w for w in product((0,1,-1),repeat=3) if any(w)),key=lambda w:(sum(map(abs,w)),[-x for x in w]))
    for kind_ in ('absent','massless'):
        for w in WS:
            c=[i for i in range(len(L)) if dot(L[i][1][:3],w)]; R=[i for i in c if i in I]
            if kind_=='absent' and not R: cd=c
            elif kind_=='massless' and len(R)==1 and L[R[0]][0]==0: cd=R
            else: continue
            i=cd[0]; g=sorted(set(I)|{i}); rk=lambda g:rank([L[j][1][:3] for j in g])
            for j in range(len(L)):
                if j not in g and dot(L[j][1][:3],w)==0 and rk(g+[j])>rk(g): g=sorted(g+[j])
            if rk(g)<3: continue
            naive+=rk(sorted(set(I)|{i}))<3; hit=(i,w,kind_,g); break
        if hit: break
    assert hit,(k,I); i,w,kind,g=hit; assert set(I)<=set(g) and i in g and rank([L[j][1][:3] for j in g])==3 and all(dot(L[j][1][:3],w)==0 for j in g if j!=i)
    assert all(dot(L[j][1][:3],w)==0 for j in I if j!=i) and dot(L[i][1][:3],w) and (L[i][0]==0 if i in I else True)
    assert (kind=='absent')==(not full)
    cnt[kind]=cnt.get(kind,0)+1; out.append(dict(route=r,sector=k,lines=I,t=t,i=i,w=[*w,0],g=g,kind=kind))
json.dump(out,open('zero_w.json','w'),separators=(',',':')); print(len(out),cnt,'determinant 0 on remaining lines + i:',naive,out[0],next(x for x in out if x['kind']=='absent'))
