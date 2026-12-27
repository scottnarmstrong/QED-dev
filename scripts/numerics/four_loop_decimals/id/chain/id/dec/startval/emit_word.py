"""Writes Num/StartMastersWord and StartMastersWordA."""
from word import *
from emit_masters import wrap,pl,cs,HEAD,END,OUT
from math import gcd
q_={j:x*(KAPPA*48) for j,x in wqe.items()}; L=[(b,u,c) for b,u,c in wl]
g=0
for A in [q_]+[c for *_,c in L]:
    for x in A.values(): g=gcd(g,int(x.content()))
q_={j:x//g for j,x in q_.items()}; L=[(b,u,{j:x//g for j,x in c.items()}) for b,u,c in L]
UT={}
for vv in range(3):
    for n in range(10):
        assert int(Un[vv,n].content())%1==0
q_={j:x*48 for j,x in q_.items()} if False else q_
o=[]
half=(len(L)+2)//3
o.append('/-- The polynomial in front of the sum of the words, divided by `s ^ 3`. The function of the table\nis `48` times the sum of the loops. -/\n'+wrap('def wordDen : List (List ℤ) := '+pl({j:x//48 if all(int(c)%48==0 for x_ in q_.values() for c in x_.coeffs()) else None for j,x in q_.items()})))
cl=[f'/-- The coefficient of the master {b} in the sum of the words. -/\n'+wrap(f'def wC{b} : List (List ℤ) := {pl(c)}') for b,u,c in L]
o.append('/-- **The masters in the sum of the words**: number, power of `s`, coefficient. -/\n'+wrap('def wordRow : List (ℕ × ℕ × List (List ℤ)) := ['+', '.join(f'({b}, {u}, wC{b})' for b,u,c in L)+']'))
for vv in range(3):
    o.append(f'/-- `48` times the sum of the words, component {vv}. -/\n'+wrap(f'def wordTab{vv} : List (List ℤ) := ['+', '.join(cs(Un[vv,n]) for n in range(10))+']'))
o.append('/-- The table of `48` times the sum of the words. -/\ndef wordTab (v : Fin 3) : List (List ℤ) := match v with\n  | 0 => wordTab0\n  | 1 => wordTab1\n  | 2 => wordTab2')
T_='The sum of the loops with two photons in terms of the masters: data'
open(OUT+'StartMastersWordA.lean','w').write(HEAD%('public import Mathlib.Data.Int.Notation',T_+', part 1\n\nThe functions are numbered as in `StartMastersRows`.')+'\n\n'.join(cl)+END)
open(OUT+'StartMastersWord.lean','w').write(HEAD%('public import Mathlib.Data.Fin.Basic\npublic import QED.FourLoop.SetOneD.Num.StartMastersWordA',T_+', part 2\n\nThe functions in `wordRow` are numbered as in `StartMastersRows`, and the numerators `wordTab`\nbelong to the common denominators given there.')+'\n\n'.join(o)+END)
ns=lambda p:sum(abs(int(c)) for c in p.coeffs())
print('g',g,'all divisible',all(int(c)%48==0 for x_ in q_.values() for c in x_.coeffs()))
def serN(T_):
    gg=0;p=1
    for n in range(TOP,-1,-1):
        x=ns(T_(n)); gg=x*p+gg if False else x*(p*ns(steps[n])//ns(steps[n]))+gg; p=p*ns(steps[n])
    return gg
N=sum(map(ns,q_.values()))*max(serN(lambda n:Un.get((v_,n),P([0]))) for v_ in range(3))+sum(sum(map(ns,c.values()))*max(serN(lambda n:nn.get((b,v_,n),P([0]))) for v_ in range(3)) for b,u,c in L)
print('W >=',(2*N).bit_length(),'max deg',max(len(x.coeffs()) for *_,c in L for x in c.values()))
