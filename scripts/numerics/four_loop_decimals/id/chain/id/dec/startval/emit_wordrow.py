"""Writes Num/StartWords.lean; arguments: lean, then the 8 integer factors of 16 redQ of the words."""
import sys,json,re,ast
from flint import fmpz_mpoly_ctx,Ordering
C=fmpz_mpoly_ctx.get(('d','s'),Ordering.lex); d,S=C.gens(); t=d-4
P='@W@/id/dec/'; N='@W@/repo/QED/FourLoop/SetOneD/Num/'
names="001122 001212 001221 010122 010212 011022 012012 012021".split()
F=[t,S,S+1,S+2,S+4,S+16,t+1,t-1,2+S+2*t,2*t-1,2*t+1,3*t+2,3*t+4,t+4,t-2,None,t+2,t+3,3*t+8]
def ev(l):
    r=C.constant(0)
    for a,b,c in l: r+=c*d**a*S**b
    return r
def fact(q):
    x=[0]*19
    for i,f in enumerate(F):
        if f is None: continue
        while True:
            g,r=divmod(q,f)
            if r!=0: break
            q=g; x[i]+=1
    assert q.total_degree()==0; return int(q.leading_coefficient()),x
def word(w):
    c=json.load(open(P+f'relations/words/{w}.json'))['certs'][0]; h=c['h']; assert h%2==0
    k0=lambda k,e:k*16**9+sum((x+6)*16**i for i,x in enumerate(list(e)+[0]*(9-len(e))))
    num=lambda e:sum(-x for x in e if x<0)
    a=4*(h//2)
    return [[i,j,z*a] for i,j,z in c['q']],[(k0(k,e),[[i,j,z*4//2**num(e)] for i,j,z in p]) for k,e,p in c['mast']]
def tree(l):
    if len(l)==1: return f'.lf {l[0]} 0 0'
    m=(len(l)+1)//2; return f'.nd {l[m-1]} ({tree(l[:m])}) ({tree(l[m:])})'
from math import lcm
W={w:word(w) for w in names}
fc={w:fact(16*ev(W[w][0])) for w in names}
keys=sorted({k for w in names for k,_ in W[w][1]})
cc=1; xx=[0]*19
for c,x in fc.values(): cc=lcm(cc,abs(c)); xx=[max(a,b) for a,b in zip(xx,x)]
def strip(x):
    while x and x[-1]==0: x=x[:-1]
    return x
if __name__=='__main__':
    print(cc,xx,len(keys)); [print(w,fc[w]) for w in names]
    if sys.argv[1:]==['trial']:
        tp=lambda p:'['+', '.join(f'({a}, {b}, {c})' for a,b,c in p)+']'
        o=[]
        for w in names:
            q,E=W[w]
            for i,(k,p) in enumerate(E): o.append(f'def p{w}_{i} : List (ℕ × ℕ × ℤ) := {tp(p)}')
            o.append(f'def w{w} : RedWord := ⟨{tp(q)}, {fc[w][0]}, {strip(fc[w][1])}, ['+', '.join(f'({k}, p{w}_{i})' for i,(k,_) in enumerate(E))+']⟩')
        o.append('def tr : T := '+tree(keys))
        o.append('def rr : Fin 8 → RedWord := !['+', '.join('w'+w for w in names)+']')
        o.append(f'theorem trial : wordsK 260 64 tr {cc} {strip(xx)} rr = true := by decide +kernel')
        open(N+'TmpTrial.lean','w').write('module\npublic import QED.FourLoop.SetOneD.Num.StartWordRow\nimport Mathlib.Data.Fin.VecNotation\n@[expose] public section\nopen QED.DimReg.GaussCert\nnamespace QED.FourLoop.QuenchedLoop.Num.TmpTrial\nopen Red\n'+'\n'.join(o)+'\nend QED.FourLoop.QuenchedLoop.Num.TmpTrial\nend\n')

def lean(con):
    """StartWords.lean; con = integer factors of 16 redQ in the Lean data of the words"""
    c=1
    for w in names: c=lcm(c,abs(con[w]))
    fmt=lambda x:'['+', '.join(map(str,strip(x)))+']'
    from emit_masters import wrap
    imp='\n'.join(f'public import QED.FourLoop.SetOneD.Num.Word{w}\npublic import QED.FourLoop.SetOneD.Num.Red.Red{w}' for w in names)
    T=wrap('def wordTree : T := '+tree(keys))
    rw=',\n  '.join(f'⟨W{w}.redQ, {con[w]}, {fmt(fc[w][1])},\n    W{w}.redE⟩' for w in names)
    s=f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartWordRow
public import QED.FourLoop.SetOneD.Num.StartOneRest
{imp}
import QED.FourLoop.SetOneD.Num.RestValues
import QED.FourLoop.SetOneD.Num.StartOneRow
import Mathlib.Tactic.FinCases

/-!
# The loops with two photons in terms of the masters

`wordEquationAll`: the sum of the loops with two photons satisfies `WordEquationAll`, from the
reductions of the eight words and one kernel check of their sum. `wordEquation` is the statement
near `s = 0`. `startValues_of_limits`: with it the four relations of `startValues_of_masters` are
proved, and the start values depend only on the two limits in the hypotheses.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num

open Red

/-- The data of the eight words. -/
def wordDatas : Fin 8 → WordData := ![{', '.join(f'W{w}.wordData' for w in names[:3])},
  {', '.join(f'W{w}.wordData' for w in names[3:6])}, {', '.join(f'W{w}.wordData' for w in names[6:])}]

/-- The reductions of the eight words, with factored denominators. -/
def redWords : Fin 8 → RedWord := ![{rw}]

/-- The packed labels in the sum of the words. -/
{T}

theorem redWords_ok : wordsK 260 64 wordTree {c}
    {fmt(xx)} redWords = true := by decide +kernel

theorem wordDatas_two : ∀ i, WordTwo i (wordDatas i).comb := by
  intro i
  fin_cases i
'''+''.join(f'  · exact W{w}.wordTwo\n' for w in names)+'''
theorem redWords_reduced : ∀ i, TopReduced (wordDatas i) (redWords i).q (redWords i).E := by
  intro i
  fin_cases i
'''+''.join(f'  · exact fun _ hd _ hs => W{w}.reduction hd hs\n' for w in names)+'''
/-- **The sum of the loops with two photons** in terms of the masters, for all `s > 0`. -/
theorem wordEquationAll : WordEquationAll :=
  wordEquationAll_of wordDatas_two redWords_reduced redWords_ok

theorem wordEquation : WordEquation := wordEquationAll.near

/-- **The start values** follow from the limit of the power series and from the relation between the
subtraction terms and the function `rhoInt`. -/
theorem startValues_of_limits {u : ℕ → ℝ} (hS : SeriesLimit oneTableD u)
    (hI : Subtraction oneTableD Inner.rhoInt) : StartValues shiftFinite u startTable :=
  startValues_of_masters hS hI masterEquations masterValues wordEquation oneEquation

end QED.FourLoop.QuenchedLoop.Num

end
'''
    open('@W@/repo/QED/FourLoop/SetOneD/Num/StartWords.lean','w').write(s)
if sys.argv[1:2]==['lean']: lean(dict(zip(names,map(int,sys.argv[2:]))))
