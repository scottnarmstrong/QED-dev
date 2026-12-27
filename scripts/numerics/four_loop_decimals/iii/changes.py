"""Integer changes of the loop momenta which map the lines of one integral to the lines of another."""
import itertools
from fractions import Fraction as Fr
def det(M): (a,b,c),(d,e,f),(g,h,i)=M; return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def inv(M):
    D=det(M); (a,b,c),(d,e,f),(g,h,i)=M
    return [[Fr(x,D) for x in r] for r in ((e*i-f*h,c*h-b*i,b*f-c*e),(f*g-d*i,a*i-c*g,c*d-a*f),(d*h-e*g,b*g-a*h,a*e-b*d))]
def changes(mom,ty,S,R):
    """all (sigma as tuple over S, X) with mom[s] X = +- mom[sigma s]; X maps the 3 loop momenta to vectors of length 4"""
    B=next((B for B in itertools.combinations(S,3) if det([mom[i][:3] for i in B])!=0),None)
    if B is None: return []
    I=inv([mom[i][:3] for i in B]); out=[]; keys={}
    for r in R:
        v=tuple(mom[r]); keys[v]=r; keys[tuple(-x for x in v)]=r
    for im in itertools.permutations(R,3):
        if any(ty[B[k]]!=ty[im[k]] for k in range(3)): continue
        for sg in itertools.product((1,-1),repeat=3):
            # mom[b] = L_b . l + e_b p  ->  L_b X + e_b p = sg mom[im]
            rhs=[[sg[k]*mom[im[k]][j]-(mom[B[k]][3] if j==3 else 0) for j in range(4)] for k in range(3)]
            X=[[sum(I[a][k]*rhs[k][j] for k in range(3)) for j in range(4)] for a in range(3)]
            if any(x.denominator!=1 for r in X for x in r) or abs(det([r[:3] for r in X]))!=1: continue
            sig=[]
            for s in S:
                w=tuple(int(sum(mom[s][a]*X[a][j] for a in range(3))+(mom[s][3] if j==3 else 0)) for j in range(4))
                r=keys.get(w)
                if r is None or ty[r]!=ty[s]: break
                sig.append(r)
            else:
                if len(set(sig))==len(S): out.append(tuple(sig))
    return sorted(set(out))
