"""Writes Num/StartMastersOne."""
from one import *
from emit_masters import wrap,pl,cs,HEAD,END,OUT
Uo=[]
T2=e*e*(e-1)*(e-1)
for n in range(10):
    if n<2:
        x=S_=None
    Uo.append(None)
mq=min(qo); cof=[Dn[TOP]//Dn[k_] for k_ in range(TOP+1)]
qz={j-mq:x for j,x in qo.items()}
for n in range(10):
    N=P([0])
    for b,c_ in row.items():
        for j,y in c_.items():
            k_=n+mq-j
            if 0<=k_<=nd[b]: N+=y*nn[b,0,k_]*(Dn[n]//Dn[k_])
    for j,y in qz.items():
        if j and n-j>=0: N-=y*Uo[n-j]*(Dn[n]//Dn[n-j])
    assert N%qz[0]==0,n
    Uo[n]=N//qz[0]
for n in range(2,10):
    a_,b_=(P(z) for z in T1[n-1]); assert Uo[n]*b_==48*a_*T2*Dn[n],n
o=['/-- The polynomial in front of the sum of the loops, divided by `s`. -/\n'+wrap('def oneDen : List (List ℤ) := '+pl(qz))]
o.append('/-- **The masters in the sum of the loops**: number, power of `s`, coefficient. -/\n'+wrap('def oneRow : List (ℕ × ℕ × List (List ℤ)) := ['+', '.join(f'({b}, {v(c_)}, {pl({j-v(c_):x for j,x in c_.items()})})' for b,c_ in sorted(row.items()))+']'))
o.append('/-- `48` times the sum of the loops and a tadpole, in units of the cube of the tadpole. -/\n'+wrap('def oneTab0 : List (List ℤ) := ['+', '.join(cs(x) for x in Uo)+']'))
o.append('/-- The table of the sum of the loops. Only the first vacuum integral occurs. -/\ndef oneTab (v : Fin 3) : List (List ℤ) := match v with\n  | 0 => oneTab0\n  | 1 => []\n  | 2 => []')
open(OUT+'StartMastersOne.lean','w').write(HEAD%('public import Mathlib.Data.Fin.Basic\npublic import Mathlib.Data.Int.Notation','The loops with one photon and one mass insertion in terms of the masters: data\n\nThe functions in `oneRow` are numbered as in `StartMastersRows`; they are the masters with two loop\nmomenta times a tadpole. The numerators `oneTab` belong to the common denominators given there.')+'\n\n'.join(o)+END)
print('ok')
