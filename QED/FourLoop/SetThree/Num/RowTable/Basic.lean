/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyBad

/-!
# From the theorem of a certificate to a row

The certificates name a label by its powers, the assembly by its packed number.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

/-- The theorem of a certificate for the powers `n` is a row for the packed number `κ`, also with
more excluded points. -/
theorem Row.holds_packLab {P : Prob} {S S' : Finset ℝ} {k κ : ℕ} {n : List ℤ} {E : Comb} {w : ℤ}
    (hκ : packLab k n = κ) (hS : S ⊆ S')
    (h : BigO S w fun d T => labelVal P d T (packLab k n) - E.val P d T) :
    (ofLabel κ E w).Holds P S' := by
  subst hκ
  exact holds_ofLabel (h.superset hS)

end QED.FourLoop.SetThree.Num
