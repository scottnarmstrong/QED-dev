/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.FastLabel
import QED.DimReg.InsSmooth
import Mathlib.Tactic.Linarith

/-!
# Bounds with a fraction as the power, for labels without numerators

* `plainDecF`: **the check** of a certificate with the power `pw / pd` of `1 / t`;
* `Prob.Shell.serLe_packVal_plainDecF`: **the bound** `B t ^ (-pw / pd)`.

The check `oneDecF` for one numerator is in `FastLabel`.
-/

@[expose] public section

open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

/-- **The check of the certificate** of a label without numerators, for the power `pw / pd` of
`1 / t`. -/
def plainDecF (P : Prob) (K k q Dd pd : ℕ) (e : FastLab Unit) : Bool :=
  Nat.beq e.bs.length 0 && e.ok P K k q Dd pd 1 fun _ => [⟨1, [], [], 0⟩]

variable {P : Prob} {K k q Dd pd : ℕ}

/-- **The bound for one certificate without numerators**, with the power `pw / pd` of `1 / t`. -/
theorem Prob.Shell.serLe_packVal_plainDecF {c D : ℤ} (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1)
    (hK : (P.sec k).K = K) (hpd : 0 < pd) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd)
    {e : FastLab Unit} (he : plainDecF P K k q Dd pd e = true) {t : ℝ} (ht : 1 ≤ t) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-((e.pw : ℝ) / pd))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 he
  have hb : e.bs = [] := List.length_eq_zero_iff.1 (Nat.eq_of_beq_eq_true h1)
  refine hP.serLe_packVal_fast hc hK hpd hDd hq one_pos h2
    (G := fun j _ => if j = 0 then 1 else 0) (fun j _ => measurable_const)
    (fun j _ r _ x _ _ => ?_) ht fun d y _ => ?_
  · split_ifs <;> simp [lval, NumTerm.val]
  · have h3 : (fun b : Fin ((P.sec k).N + (P.sec k).M) => cntL (b : ℕ) e.bs) = 0 := by
      rw [hb]; rfl
    rw [h3, QED.DimReg.F3cJet.insPow_zero]
    simp

end QED.DimReg.GaussCert

end
