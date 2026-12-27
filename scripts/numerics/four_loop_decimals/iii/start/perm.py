"""Symmetries (Perm of GaussCert/Perm.lean) between labels of two sectors of `joined` = shell ++ prob."""
import sys,itertools; sys.dont_write_bytecode=True
import sympy as sp
from shell import SECS,paths
from exist import sectors,li
def vec(x): return (x[0],x[1],tuple(x[2]))
JO=[[vec(v) for v in s[2]] for s in SECS]+[[vec(v) for v in s[2]] for s in sectors()]; OFF=len(SECS)
def key(k,n): return k*16**9+sum((x+6)*16**i for i,x in enumerate(n))+sum(6*16**i for i in range(len(n),9))
def key0(k,n): # digits only up to the number of variables
    return k*16**9+sum((x+6)*16**i for i,x in enumerate(n))
def span(us):
    for c in itertools.combinations(range(len(us)),3):
        M=sp.Matrix([us[i][:3] for i in c])
        if M.det()!=0:
            D=M.det(); I=(M.inv()*D)
            return int(D),[[int(I[a,c.index(i)]) if i in c else 0 for i in range(len(us))] for a in range(3)]
def perm(k,n,k2,n2):
    a=[i for i,x in enumerate(n) if x>0]; b=[i for i,x in enumerate(n2) if x>0]
    assert all(x>=0 for x in list(n)+list(n2)) and len(a)==len(b),(a,b)
    S,S2=JO[k],JO[k2]
    for sg in itertools.permutations(b):
        if any(n[i]!=n2[j] or S[i][:2]!=S2[j][:2] for i,j in zip(a,sg)): continue
        us=[S[i][2] for i in a]; vs=[S2[j][2] for j in sg]
        c=next(c for c in itertools.combinations(range(len(a)),3) if sp.Matrix([vs[i][:3] for i in c]).det()!=0)
        for eps in itertools.product((1,-1),repeat=3):
          for ext in (1,-1):
            # rows: vs[c] and e4 -> eps us[c], ext e4
            M=sp.Matrix([list(vs[i]) for i in c]+[[0,0,0,1]]); R=sp.Matrix([[e*x for x in us[i]] for e,i in zip(eps,c)]+[[0,0,0,ext]])
            A=M.inv()*R
            if any(x.q!=1 for x in A) or abs(A[:3,:3].det())!=1: continue
            if all(tuple(sp.Matrix([list(v)])*A) in (tuple(u),tuple(-x for x in u)) for u,v in zip(us,vs)):
                B=A[:3,:3].inv(); d1,c1=span(us); d2,c2=span(vs); f=lambda M:li(li(map(int,M.row(i))) for i in range(M.rows))
                return f"⟨{k}, {k2}, {li(f'({i}, {j})' for i,j in zip(a,sg))}, {f(A)}, {f(B)}, ({d1}, {d2}), ({li(map(li,c1))}, {li(map(li,c2))})⟩"
    raise Exception('no symmetry')
