"""genlab.py [num|conv]: data for EndPlanG.labOk: tables of ranks of the families and labels with certificates (term A)."""
import json,sys,itertools
import numpy as np
from fractions import Fraction as Fr
from sympy import Matrix
H=json.load(open('families.json')); C={r['i']:r for r in json.load(open('cert.json'))}
def rk(rows): return int(np.linalg.matrix_rank(np.array(rows,float))) if rows else 0
def table(k):
    u=[x[2][:4] for x in H['fam'][k][:11]]; R=0
    for T in range(2**11): R|=rk([u[i] for i in range(11) if T>>i&1])<<(4*T)
    return R
def comb(k,C,w):
    A=Matrix([[H['fam'][k][i][2][j] for i in C] for j in range(4)]); b=Matrix(w[:4]); s=A.gauss_jordan_solve(b); x=s[0].subs({p:0 for p in s[1]})
    assert A*x==b and all(v.q==1 for v in x),(k,C,w,x); return [(i,int(v)) for i,v in zip(C,x)]
def flatdata(den,up,cs,ls,far):
    M=lambda p:sum(1<<a for a,x,e in ls if p(e)); el=0 if far else M(lambda e:e); hv=M(lambda e:e) if far else 0
    B=('false','true'); T='['+', '.join(f'⟨{a}, {x}, {B[bool(e) and not far]}, {B[bool(e) and far]}⟩' for a,x,e in ls)+']'
    L=', '.join(f'({1<<a}, {x}, {x if e and not far else 2*x})' for a,x,e in ls); return f'⟨⟨{den}, {T}, {up}, [{", ".join("(%d, %d)"%c for c in cs)}]⟩, [{L}], {M(lambda e:1)}, {hv}, {el}, {M(lambda e:not e) if not far else M(lambda e:1)}, {2*den}, {8*den}⟩'
def lab(i,f,n,flat=False):
    r=C[i]; t=next(t for t in r['terms'] if t['term']=='A'); den=t['D']; up=Fr(t['up'])*den; assert up.denominator==1
    g={x[0]:x[2] for x in t['groups']}; b=next((a for a in range(11,14) if n[a]<0),None); cv=cw=[]
    if b is not None: cv,cw=[[(w,comb(f,c,H['fam'][f][b][q])) for c,w in g[x]] for x,q in (('v',2),('w',3))]
    fm=lambda cs:'['+', '.join('(%d, [%s])'%(w,', '.join('(%d, %d)'%y for y in l)) for w,l in cs)+']'
    key=(f<<56)|sum((n[a]+6)<<(4*a) for a in range(14))
    ls=[a for a in range(11) if n[a]>0]; e4=lambda a:H['fam'][f][a][2][4]; assert all((H['fam'][f][a][0]!=0)==(e4(a)!=0) for a in range(11))
    if flat: return flatdata(den,up,[(w,sum(1<<a for a,_ in l)) for w,l in list(cv)+list(cw)],[(a,den*n[a],e4(a)!=0) for a in ls],far=False)
    return f'({key}, ⟨{den}, {up}, {"none" if b is None else f"some {b}"}, {fm(cv)}, {fm(cw)}⟩)'
if __name__=='__main__':
    J=[(i,f,n) for i,f,n,c in H['fn'] if c and (min(n)<0)==(sys.argv[1]=='num')]
    F=sorted({f for _,f,_ in J}); print('def ranks : List (ℕ × ℕ) := ['+',\n  '.join(f'({f}, {hex(table(f))})' for f in F)+']')
    print('def labs : List (ℕ × EndPlanG.Lab) := [\n  '+',\n  '.join(lab(*j) for j in J)+']')
