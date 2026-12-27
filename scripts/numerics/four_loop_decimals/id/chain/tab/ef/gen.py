"""Writes ElectronTable.lean."""
import sys; sys.argv=['x']
exec(open('mk.py').read().split("if __name__=='__main__':")[0])
o=[]
hdr='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.EuclideanForm

/-!
# Trace tables of the words with two photons

The Dirac trace of a closed loop with six lines of mass one, contracted over the polarizations of
the photons, is a combination of products of scalar products of different lines. Each line occurs at
most once in a product, so there are 76 products (`matchings`), one for every set of disjoint pairs
of lines. `traceTable l` is the list of the coefficients and products for the word `l`. The
coefficients are data. That they give the trace is the statement `TraceStatement` of
`QED.FourLoop.SetOneD.ElectronForm`.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop

/-- The sets of disjoint pairs of the six lines: the empty one, 15 with one pair, 45 with two pairs
and 15 with three pairs. -/
def matchings : List (List (Fin 9 × Fin 9)) := [
'''
def wrap(items,ind='  '):
    out=[];cur=ind
    for k,x in enumerate(items):
        s=x+(',' if k<len(items)-1 else ']')
        if len(cur)+len(s)+1>98: out.append(cur.rstrip()); cur=ind
        cur+=s+' '
    out.append(cur.rstrip()); return '\n'.join(out)
o.append(hdr+wrap(['['+', '.join('(%d, %d)'%p for p in b)+']' for b in B])+'\n')
o.append('''
/-- The coefficients of `matchings` for the 15 words in which photon `1` comes first. A word is given
by the numbers `0` for the external vertex, `1` and `2` for the photons. -/
def traceData : List (List ℕ × List ℤ) := [
''')
ks=sorted(C)
for j,w in enumerate(ks):
    o.append('  (['+', '.join(map(str,w[1:]))+'], [\n'+wrap([str(c) for c in C[w]],'    ')+')'+(',' if j<14 else ']')+'\n')
o.append('''
/-- The number of a vertex, if `first` is the photon that comes first. -/
def letterCode (first : Letter 2) : Letter 2 → ℕ
  | .leg => 0
  | .light i => if Letter.light i = first then 1 else 2
  | .mass => 3

/-- A word with its photons numbered in the order in which they occur. -/
def wordCode (l : List (Letter 2)) : List ℕ :=
  l.map (letterCode ((l.find? fun b => b ≠ .leg).getD .leg))

/-- The coefficients and the products of scalar products in the trace of the word `l`. -/
def traceTable (l : List (Letter 2)) : List (ℤ × List (Fin 9 × Fin 9)) :=
  ((traceData.lookup (wordCode l)).getD []).zip matchings

/-- Every word with two photons has its table, and in every product each of the six lines occurs at
most once. -/
theorem traceTable_spec : ∀ l ∈ loopWords 2 0, (traceTable l).length = 76 ∧
    ∀ r ∈ traceTable l, r.2.length ≤ 3 ∧ (r.2.flatMap fun p => [p.1, p.2]).Nodup ∧
      ∀ p ∈ r.2, p.1 < 6 ∧ p.2 < 6 := by
  decide +kernel

end QED.FourLoop.QuenchedLoop
end
''')
open('@W@/repo/QED/FourLoop/SetOneD/ElectronTable.lean','w').write(''.join(o))
