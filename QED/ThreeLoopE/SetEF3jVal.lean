/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCertRows
public import QED.ThreeLoopE.SetECertF3j
public import QED.ThreeLoopE.SetEF3jJet9

/-!
# The value function of `f3j` and its reduction

`f3jVal` is the value of the integrals of `f3j` at integer labels, numerators included: the
continued Lee–Pomeransky integral `jetVal` of `f3jSplit9.jet` in the Minkowski sign.

* `f3jVal_eq_zero`: the scaleless sectors of `f3j`, at every label.
* `f3jVal_reduction`: at every irrational `d` with `q(d) ≠ 0`, the target combination of `f3j` is
  the certified combination of its masters.
-/

public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg QED.DimReg.Sector
open QED.DimReg.F3cJet QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The value function of `f3j`.** -/
@[expose] noncomputable def f3jVal : (Fin f3j.nProp → ℤ) → ℂ → ℂ := f3jSplit9.jet.certVal

/-! ### The checks -/

private theorem ibp00 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 0 0 = true := by
  decide +kernel

private theorem ibp01 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 0 1 = true := by
  decide +kernel

private theorem ibp02 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 0 2 = true := by
  decide +kernel

private theorem ibp03 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 0 3 = true := by
  decide +kernel

private theorem ibp10 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 1 0 = true := by
  decide +kernel

private theorem ibp11 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 1 1 = true := by
  decide +kernel

private theorem ibp12 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 1 2 = true := by
  decide +kernel

private theorem ibp13 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 1 3 = true := by
  decide +kernel

private theorem ibp20 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 2 0 = true := by
  decide +kernel

private theorem ibp21 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 2 1 = true := by
  decide +kernel

private theorem ibp22 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 2 2 = true := by
  decide +kernel

private theorem ibp23 : jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) 2 3 = true := by
  decide +kernel

private theorem ibp : ∀ i < f3j.nLoop, ∀ j < f3j.nMom,
    jetIbpRow f3j 4 (f3jU9 ++ f3jΦ9) i j = true := fun i hi j hj =>
  match i, j, hi, hj with
  | 0, 0, _, _ => ibp00
  | 0, 1, _, _ => ibp01
  | 0, 2, _, _ => ibp02
  | 0, 3, _, _ => ibp03
  | 1, 0, _, _ => ibp10
  | 1, 1, _, _ => ibp11
  | 1, 2, _, _ => ibp12
  | 1, 3, _, _ => ibp13
  | 2, 0, _, _ => ibp20
  | 2, 1, _, _ => ibp21
  | 2, 2, _, _ => ibp22
  | 2, 3, _, _ => ibp23
  | _ + 3, _, h, _ => absurd h (by change ¬ _ < 3; omega)
  | _, _ + 4, _, h => absurd h (by change ¬ _ < 4; omega)

private theorem zero_ok : jetZeroOk f3j 4 f3jSplit9.jet.g f3jFacetG = true := by
  change jetZeroOk f3j 4 f3jSplit9.g f3jFacetG = true
  decide +kernel

private theorem chain_ok : JetFamily.chainOk f3j [6, 7, 8] f3jSteps = true := by
  decide +kernel

private theorem off_cases : ∀ b : Fin 9, b ∉ Set.range f3jSplit9.g → (b : ℕ) ∈ [6, 7, 8] := by
  decide +kernel


/-! ### The relations -/

/-- **The scaleless sectors** of `f3j` vanish. -/
theorem f3jVal_eq_zero {n : Fin f3j.nProp → ℤ} {S : List ℕ} (hS : S ∈ f3j.zeroSectors)
    (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) : f3jVal n d = 0 :=
  JetFamily.certVal_eq_zero (F := f3j) f3jSplit9.jet rfl (G := f3jFacetG) rfl (fun _ _ => rfl)
    zero_ok hS hν hd

/-- **The reduction of `f3j` for its value function**, at irrational `d` with `q(d) ≠ 0`. -/
theorem f3jVal_reduction {d : ℂ} (hd : Irr d) (hq : Poly.eval d f3jDen ≠ 0) :
    (f3jTarget.map fun t => Poly.eval d t.2 * f3jVal (toVec f3j.nProp t.1) d).sum =
      (f3jMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d f3jDen * f3jVal (toVec f3j.nProp m.1) d).sum := by
  exact f3j_reduction_of_chainHyp f3jVal d (f3jSplit9.jet.certVal_chain (F := f3j)
    (P := f3jU9 ++ f3jΦ9) (jetIbpOk_of_rows ibp) rfl rfl off_cases hd
    (fun _ hS _ hν => f3jVal_eq_zero hS hν hd) chain_ok) hq

end QED.ThreeLoopE
