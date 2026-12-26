/-
Adapted estimates for individual factors from QED/ChainProof/RepsIntBBIntegrand.lean and
QED/ChainProof/RepsIntBBRot.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.BubbleTerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! # Uniform bounds on a contour rectangle and on the interior ray -/

@[expose] public section
open Complex QED.WickModel QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
namespace QED.ChainPilot.Energy
noncomputable section

variable {n r : ℕ} (D : Data n r) (P : Params)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem after (z : ℂ) (t : ℝ) (y : Spatial) :
    cv D.p + cv D.transfer - arg z t y =
      mk (z * ↑(-t) + ↑(D.p 0 + D.transfer 0)) (Fin.tail D.p + Fin.tail D.transfer - y) := by
  rw [arg,cv_eq_mk,cv_eq_mk,mk_add,mk_sub]
  congr 1
  push_cast
  ring

theorem before (z : ℂ) (t : ℝ) (y : Spatial) :
    cv D.p - arg z t y = mk (z * ↑(-t) + ↑(D.p 0)) (Fin.tail D.p - y) := by
  rw [arg,cv_eq_mk,mk_sub]
  congr 1
  push_cast
  ring

theorem spin_bound {k : Mom} {A B : ℝ}
    (h₁ : ‖epC P.m P.ε (cv D.p + cv D.transfer - k)‖ ≤ A)
    (h₂ : ‖epC P.m P.ε (cv D.p - k)‖ ≤ B) :
    ‖spin D P k‖ ≤ gammaBound ^ 3 * A * B := by
  refine ((norm_entry_le _ _ _).trans (norm_outerChainC_le _ _ _ _ _ _ _)).trans ?_
  have := gammaBound_nonneg
  have ha := (norm_nonneg _).trans h₁
  gcongr

theorem spin_rect (hε : 0 < P.ε) (y : Spatial) {u : ℝ} (hu : u ≤ 1)
    (hp : u * D.p 0 ^ 2 ≤ P.ε / 4) (hp' : u * (D.p 0 + D.transfer 0) ^ 2 ≤ P.ε / 4) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ rotRect u, ∀ t, ‖spin D P (arg z t y)‖ ≤ C := by
  obtain ⟨A,hA,f⟩ := exists_epC_rect P.m P.ε _ (Fin.tail D.p + Fin.tail D.transfer - y) hε hu hp'
  obtain ⟨B,hB,g⟩ := exists_epC_rect P.m P.ε _ (Fin.tail D.p - y) hε hu hp
  have := gammaBound_nonneg
  refine ⟨gammaBound ^ 3 * A * B,by positivity,fun z hz t => spin_bound D P ?_ ?_⟩
  · rw [after]
    exact (f z hz (-t) _ rfl).trans (mul_le_of_le_one_right hA
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))))
  · rw [before]
    exact (g z hz (-t) _ rfl).trans (mul_le_of_le_one_right hB
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))))

theorem spin_rot (hε : 0 < P.ε) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hp : s * D.p 0 ^ 2 ≤ P.ε / 4) (hp' : s * (D.p 0 + D.transfer 0) ^ 2 ≤ P.ε / 4) :
    ∃ C, 0 ≤ C ∧ ∀ t y, ‖spin D P (arg (1+s*I) t y)‖ ≤ C := by
  obtain ⟨A,hA,f⟩ := exists_epC_rot P.m P.ε _ hs hs1 hε hp'
  obtain ⟨B,hB,g⟩ := exists_epC_rot P.m P.ε _ hs hs1 hε hp
  have := gammaBound_nonneg
  refine ⟨gammaBound ^ 3 * A * B,by positivity,fun t y => spin_bound D P ?_ ?_⟩
  · rw [after]
    exact (f _ (-t) _ rfl).trans (mul_le_of_le_one_right hA (inv_le_one_of_one_le₀ (one_le_sig _ _)))
  · rw [before]
    exact (g _ (-t) _ rfl).trans (mul_le_of_le_one_right hB (inv_le_one_of_one_le₀ (one_le_sig _ _)))

theorem del_rect (hε : 0 < P.ε) (y : Spatial) (u : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ rotRect u, ∀ t, ‖delta P (arg z t y)‖ ≤ C * (1+|t|)⁻¹^4 := by
  have hz0 : u * (0:ℝ)^2 ≤ P.ε / 4 := by simp; positivity
  let A := fun M : ℝ => kRect 0 (sq3 y + M ^ 2) P.ε * 2
  have ha (M : ℝ) : 0 ≤ A M :=
    mul_nonneg (kRect_pos (add_nonneg (sq3_nonneg y) (sq_nonneg M)) hε).le (by norm_num)
  refine ⟨‖(P.Λ:ℂ)^2-(P.mγ:ℂ)^2‖ * A P.mγ * A P.Λ,
    mul_nonneg (mul_nonneg (norm_nonneg _) (ha _)) (ha _),?_⟩
  intro z hz t
  have hd (M : ℝ) :
      ‖(denC M P.ε (arg z t y))⁻¹‖ ≤ A M * (1+|t|)⁻¹^2 := by
    refine (norm_inv_denC_rect hz hε hz0 M y t rfl).trans ?_
    unfold A
    rw [mul_assoc,div_eq_mul_inv,inv_pow]
    apply mul_le_mul_of_nonneg_left _ (kRect_pos (add_nonneg (sq3_nonneg y) (sq_nonneg M)) hε).le
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity),inv_mul_eq_div,div_le_iff₀ (by positivity)]
    nlinarith [sq_abs t,sq_nonneg (1-|t|)]
  exact delta_bound P (nz_rect hz hε hz0 y t rfl) (ha _) (hd P.mγ) (hd P.Λ)

theorem del_rot (hε : 0 < P.ε) {s : ℝ} (hs : 0 < s) :
    ∃ C, 0 ≤ C ∧ ∀ t y, ‖delta P (arg (1+s*I) t y)‖ ≤ C * (sig t y)⁻¹^4 := by
  have h0 : s * (0:ℝ)^2 ≤ P.ε / 4 := by simp; positivity
  have := kRot_pos (a := 0) hs hε
  refine ⟨‖(P.Λ:ℂ)^2-(P.mγ:ℂ)^2‖ * (3*kRot s 0 P.ε) * (3*kRot s 0 P.ε),
    by positivity,fun t y => ?_⟩
  exact delta_bound P (nz_rot hs hε h0 y t rfl) (by positivity)
    (norm_inv_denC_rot' hs hε P.mγ y t) (norm_inv_denC_rot' hs hε P.Λ y t)

end
end QED.ChainPilot.Energy
end
