"""Writes QED/FourLoop/SetOneD/Num/Rel/StillSectors.lean: the sectors at external square 0, with the
arguments of the proofs copied from Num/Rel/Exist*.lean."""
import glob
from paths import SRC,OUT
D=SRC+'Num/Rel/'; KS=(0,2,4,7,11,17,27)
src=''.join(open(f).read() for f in sorted(glob.glob(D+'Exist*.lean')))
def args(k):
    i=src.index('(τ := tab%d)'%k); j=src.index('(by decide',i); return src[i:j].rstrip()
H='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.Rel.Good

/-!
# The sectors at rest

The sectors 0, 2, 4, 7, 11, 17, 27 have no external momentum in their lines. `stillProb` is the
problem with external square `0`; its sectors have the numbers of `sectors`, and the numbers that
do not occur stand for the sector 0. `still_relation_of_check`: a certificate for `stillProb` is a
relation between values at rest.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num.Rel

/-- The numbers of the sectors at rest, with `0` for the numbers that do not occur. -/
def stillNumbers : List ℕ := (List.range 28).map fun k =>
  if k ∈ [2, 4, 7, 11, 17, 27] then k else 0

/-- **The problem with external square `0`.** -/
def stillProb : Prob := ⟨3, 0, 0, stillNumbers.map prob.sec⟩

/-- The sectors at rest. -/
def stillSectors : List Sector := stillNumbers.map fun k => sectors.getD k ⟨0, [], []⟩

theorem stillProb_sq {t : ℝ} : stillProb.sq t = 0 := by simp [Prob.sq, stillProb]

theorem same_still : Same stillProb stillSectors := by
  constructor <;> decide +kernel

'''
o=[H]
for k in KS:
    o.append('theorem stillFine%d {d t : ℝ} (hd : Irr d) (ht : 0 < t) : stillProb.Fine d t %d :=\n  Prob.fine_of_ok %s\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hd ht\n    stillProb_sq.ge\n\n'%(k,k,args(k)))
o.append('''theorem stillFine {d t : ℝ} (hd : Irr d) (ht : 0 < t) :
    ∀ k < stillProb.secs.length, stillProb.Fine d t k := by
  intro k hk
  have hk' : k < 28 := hk
  have h0 := stillFine0 hd ht
  interval_cases k
%s

/-- **All labels of the sectors at rest have values.** -/
theorem stillProb_good {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : stillProb.Good d s where
  pos := by have := hd.1; linarith
  irr := irr_of_mem hd
  nonneg := hs.le
  le k := by
    by_cases hk : k < 28
    · have h : ∀ k < 28, (stillProb.sec k).N + (stillProb.sec k).M ≤ 9 := by decide +kernel
      exact h k hk
    · have h : stillProb.secs.length = 28 := rfl
      rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  fine := stillFine (irr_of_mem hd) hs

/-- **A certificate for the sectors at rest is a relation between values at rest.** -/
theorem still_relation_of_check {W D : ℕ} {T : T} {E : List (ℕ × List (ℕ × ℕ × ℤ))}
    {l : List (Stp stillProb)} (hE : ∀ p ∈ E, Proper stillSectors p.1)
    (hc : check W D T E l = true) : Expands (fun _ _ => 0) (combOf stillSectors true E) :=
  expands_of_check same_still (fun _ _ => stillProb_sq)\n    (fun _ hd _ hs => stillProb_good hd hs) hE hc

end QED.FourLoop.QuenchedLoop.Num.Rel
'''%'\n'.join('  · exact %s'%('stillFine%d hd ht'%k if k in KS[1:] else 'h0') for k in range(28)))
open(OUT+'Num/Rel/StillSectors.lean','w').write(''.join(o))
