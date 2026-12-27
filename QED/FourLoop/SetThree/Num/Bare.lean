/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FamilyA
public import QED.FourLoop.SetThree.Num.FamilyB
public import QED.FourLoop.SetThree.Num.FamilyC
public import QED.FourLoop.SetThree.Num.FamilyD
public import QED.FourLoop.SetThree.Num.FamilyG
public import QED.FourLoop.SetThree.Num.FamilyH
public import QED.FourLoop.SetThree.Num.FamilyI
public import QED.FourLoop.SetThree.Num.FamilyJ
public import QED.FourLoop.SetThree.Num.Exist

/-!
# The ten bare densities with one massive photon

`hasVal_bare`: for each of the ten families of set (e) and each photon `p`, the bare density times
`exp (-T a_p)` has a value, which is the combination `bareVal` of values of labels of `prob`. The
families `f3e` and `f3f` have the densities of `f3b` and `f3d`. `hasVal_bare_sum` is the sum over
the three photons, in the form that `hasVal_crossB` needs.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)
open QED.ChainProof.SetECrossDom (bareRho)

namespace QED.FourLoop.SetThree.Num

/-- The label to which the products of linear forms are applied, for each family and photon. -/
def bareTop : Fin 10 → Fin 3 → ℕ :=
  ![topA, topB, topC, topD, topB, topD, topG, topH, topI, topJ]

/-- The labels of the ten bare densities, for each massive photon. -/
noncomputable def bareTgt : Fin 10 → Fin 3 → List Tgt :=
  ![tgtA, tgtB, tgtC, tgtD, tgtB, tgtD, tgtG, tgtH, tgtI, tgtJ]

/-- The value of the bare density of the family `f` with the massive photon `p`. -/
noncomputable def bareVal (d T : ℝ) (f : Fin 10) (p : Fin 3) : ℂ :=
  ((bareTgt f p).map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 (bareTop f p)).sum

/-- **The bare densities with one massive photon.** -/
theorem hasVal_bare {d T : ℝ} (hd : 0 < d) (hd' : Irr d) (hT : 0 < T) (f : Fin 10) (p : Fin 3) :
    HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a p)) : ℂ) * bareRho d f a)
      (bareVal d T f p) := by
  have h (k : ℕ) (hk : k < 24) := (fams k (by omega)).fine hd' hT
  have hp := p.2
  fin_cases f
  · exact hasVal_bareA hd p (h _ (by omega))
  · exact hasVal_bareB hd p (h _ (by omega))
  · exact hasVal_bareC hd p (h _ (by omega))
  · exact hasVal_bareD hd p (h _ (by omega))
  · exact hasVal_bareB hd p (h _ (by omega))
  · exact hasVal_bareD hd p (h _ (by omega))
  · exact hasVal_bareG hd p (h _ (by omega))
  · exact hasVal_bareH hd p (h _ (by omega))
  · exact hasVal_bareI hd p (h _ (by omega))
  · exact hasVal_bareJ hd p (h _ (by omega))

/-- **The bare densities with each photon massive in turn.** -/
theorem hasVal_bare_sum {d T : ℝ} (hd : 0 < d) (hd' : Irr d) (hT : 0 < T) (f : Fin 10) :
    HasVal (fun a : Fin 3 → ℝ => ((∑ p, Real.exp (-(T * a p)) : ℝ) : ℂ) * bareRho d f a)
      (∑ p, bareVal d T f p) := by
  refine (HasVal.finset_sum Finset.univ fun p _ => hasVal_bare hd hd' hT f p).congr fun a _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]

end QED.FourLoop.SetThree.Num
