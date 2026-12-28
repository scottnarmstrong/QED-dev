/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelConv
public import QED.FourLoop.LoopB.LabelRow
public import QED.FourLoop.LoopB.NumberJoin

/-!
# A combination of labels which vanishes at `x = 1`

* `Cert.Ok.tendsto_zero_one`: **a certificate at `x = 1` proves that a combination of labels tends
  to zero for `d → 4`**, if its functions are labels that converge and their coefficients vanish at
  `d = 4`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Matrix
open QED.Algebra.RowCert QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.LoopB.Families (OpOne)
open QED.FourLoop.SetThree.Num (toFour)

variable {N : ℕ}

/-- **A combination of labels tends to zero at `x = 1`.** The test `zero` says that the coefficient
of each function vanishes at `d = 4`. -/
theorem Cert.Ok.tendsto_zero_one {C : Cert N} {S : Fin N → Side} {b : Side} (h : C.Ok S b 0)
    (tab : C.tab.All (OpOne C.P)) (low : C.P.low C.ρ C.g₀ = true)
    (lead : evp (coefL C.P C.g₀ C.ρ) 1 ≠ 0)
    (zero : ∀ j, C.entTest j 0 0 0 [1] [[]] = true) {κ : Fin N → ℕ}
    (hS : ∀ j, S j = NumberB.one (κ j)) (conv : ∀ j, Families.convLab (κ j) = true) :
    Tendsto (fun d : ℝ => (sideVal (lab d 1) 1 ((d : ℂ) - 4) b).re) toFour (𝓝 0) := by
  have h0 : ((C.P.pol C.g₀).coeff C.ρ).eval₂ (Int.castRingHom ℂ) 1 ≠ 0 := by
    simpa using lead_ne lead
  have h1 := h.tendsto_one tab h0 fun _ => 0
  have h2 : Tendsto (fun d : ℝ => C.coeff (fun _ => 0) 0 d 1 ⬝ᵥ fam S (fun _ => 0) d 1) toFour
      (𝓝 0) := by
    suffices h6 : ∀ j, Tendsto (fun d : ℝ => C.coeff (fun _ => 0) 0 d 1 j *
        fam S (fun _ => 0) d 1 j) toFour (𝓝 0) by
      simpa [dotProduct] using tendsto_finsetSum Finset.univ fun j _ => h6 j
    intro j
    have h3 : Tendsto (fun d : ℝ => C.coeff (fun _ => 0) 0 d 1 j) toFour (𝓝 0) := by
      have h4 := Cert.tendsto_one_of_test (zero j) low h0 (by simp [evp]) le_rfl
      simpa [expRem, evp, Cert.coeff, Cert.quot] using h4
    have h5 : (fun d : ℝ => fam S (fun _ => 0) d 1 j) =O[toFour] fun _ => (1 : ℝ) := by
      refine (Asymptotics.IsBigO.trans (.of_bound 1 (.of_forall fun d => ?_))
        (isBigO_convLab_one (conv j))).trans (.of_bound 1 (.of_forall fun d => by simp))
      rw [fam, hS, NumberB.sideVal_one, pow_zero, div_one, one_mul]
      exact Complex.abs_re_le_norm _
    exact h3.zero_mul_isBoundedUnder_le (h5.isBoundedUnder_le)
  simpa using h1.add h2

end QED.FourLoop.LoopB.Passage

end
