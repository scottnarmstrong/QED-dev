/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.FastLabel

/-!
# Fractional powers for labels with two numerators

* `twoDecF`: **the check** of a certificate of a label with two numerators, for the power `pw / pd`
  of `1 / t`. For `pd = 1` it is `twoOkF`;
* `Prob.Shell.serLe_packVal_twoDecF`: **the bound** `B t ^ (-pw / pd)` for a label that passes it.
-/

@[expose] public section

open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.GaussCert

/-- **The check of the certificate** of a label with two numerators, for the power `pw / pd` of
`1 / t`. -/
def twoDecF (P : Prob) (K k q Dd pd : ℕ) (e : FastLab NumTwo) : Bool :=
  let b := (P.sec k).var (e.bs.getD 0 0)
  let c := (P.sec k).var (e.bs.getD 1 0)
  let V := e.num.V P k
  Nat.beq e.bs.length 2 && (Nat.blt (e.bs.getD 0 0) K && (Nat.blt (e.bs.getD 1 0) K &&
    (b.natOk && (c.natOk &&
      (e.rs.all (fun r => r.o.ok P.L e.on.length V b.u b.v c.u c.v) &&
        e.ok P K k q Dd pd 4 (twoT P.L e.on.length V b c 0))))))

variable {P : Prob} {K k q Dd pd : ℕ}

/-- **The bound for one certificate with two numerators**, with the power `pw / pd` of `1 / t`. -/
theorem Prob.Shell.serLe_packVal_twoDecF {c D : ℤ} (hP : P.Shell k c D) (hc : (c : ℝ) / D < 1)
    (hK : (P.sec k).K = K) (hpd : 0 < pd) (hDd : 0 < Dd) (hq : q ≤ 2 * Dd) {e : FastLab NumTwo}
    (he : twoDecF P K k q Dd pd e = true) {t : ℝ} (ht : 1 ≤ t) :
    ∃ F : ℝ → ℝ, SerLe (2 * q / Dd) F (e.B * t ^ (-((e.pw : ℝ) / pd))) ∧
      ∀ d : ℝ, |d - 4| ≤ 2 * q / Dd → Irr d → 0 < d → P.packVal K d t e.key = F (d - 4) := by
  simp only [twoDecF, Bool.and_eq_true] at he
  obtain ⟨h1, h2, h2', h3, h3', h4, h5⟩ := he
  obtain ⟨b, b', hb⟩ := List.length_eq_two.1 (Nat.eq_of_beq_eq_true h1)
  have hb0 : e.bs.getD 0 0 = b := by rw [hb]; rfl
  have hb1 : e.bs.getD 1 0 = b' := by rw [hb]; rfl
  rw [hb0] at h2 h3 h4 h5
  rw [hb1] at h2' h3' h4 h5
  refine hP.serLe_packVal_fast hc hK hpd hDd hq four_pos h5
    (G := twoG P.L ((P.sec k).var b) ((P.sec k).var b')) (fun j hj => measurable_twoG _ _ _ hj)
      (fun j hj r hr x hx hU => (abs_twoG_le hx hU (List.all_eq_true.1 h4 r hr) hj).trans
        (lval_twoT_le hU.le _ _ _ hj)) ht fun d y hy => ?_
  rw [hb]
  exact insPow_twoG hK h2 h2' h3 h3' t d y hy

end QED.DimReg.GaussCert

end
