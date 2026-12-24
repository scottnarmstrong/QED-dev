/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Pair3

/-!
# The weight-one terms of row `1`

The terms `d₁ N(9;i)`, `i = 1, 3, 7`, of `J₃`: their `t` integrals are elementary in `u`.
Both charts are covered, with the notation of `SetEI1Pair3`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog

namespace QED.ThreeLoopE

variable {h D k u : ℝ}

/-- The data `A`, `ρ`, `n` of the affine form `i`: `a_i = A (t + 1)ⁿ` and `r_i = ρ (t + 1)`. -/
noncomputable def n9Data (h D k : ℝ) : Fin 3 → ℝ × ℝ × ℕ
  | 0 => ((h + (D + k)) / k, (h + (D + k)) / k, 1)
  | 1 => (lkQ h D k / (k * (D + k)), lkQ h D k / (k * (h + (D + k))), 2)
  | 2 => ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) / (k * (D + k)) ^ 2,
      ((h + D) * (D + k) + h * k) / k ^ 2, 3)

/-- **The weight-one terms of row `1`**, `i = 1, 3, 7`. The integral has no pole; it is stated as a
principal value at any point `|c|`, to be added to the other terms. -/
theorem n9_value (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) (hD : D ≠ 0)
    (hu : 0 < u) {c : ℝ} (hc : c ≠ 0) (j : Fin 3) :
    HasPVFP (fun t => let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
      t * (t * (1 + t) ^ 2 * (i1J3D y 1 * i1J3N y 9 (![1, 3, 7] j)))) |c|
      (-(D + k) ^ 4 / (2 * (h + (D + k)) ^ 2 * (u * (D + k) + h) * D) *
        ((k / h * log (n9Data h D k j).1 + log (h / k / (n9Data h D k j).2.1) /
          (h / k - (n9Data h D k j).2.1)) * log (lkTb h D) -
            (n9Data h D k j).2.2 * (k / h) * mwordInf [lkTb h D, 1])) := by
  have hQ := lkQ_pos hh hH hG
  have hT : 0 < lkTb h D := by unfold lkTb; positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  obtain ⟨hA, hρ, ea, er⟩ : 0 < (n9Data h D k j).1 ∧ 0 < (n9Data h D k j).2.1 ∧
      (∀ t > 0, (i1LastAffine (y t) (![1, 3, 7] j)).1 =
        (n9Data h D k j).1 * (t + 1) ^ (n9Data h D k j).2.2) ∧
      ∀ t > 0, i1J3Ratio (y t) (![1, 3, 7] j) = (n9Data h D k j).2.1 * (t + 1) := by
    fin_cases j <;> simp only [n9Data] <;> refine ⟨by positivity, by positivity, fun t ht => ?_,
      fun t ht => ?_⟩ <;> simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ] <;> field_simp <;> ring
  generalize n9Data h D k j = d at *
  obtain ⟨A, ρ, n⟩ := d
  set C := -(D + k) ^ 4 / (2 * (h + (D + k)) ^ 2 * (u * (D + k) + h) * D) with hC
  set κ := k / h * log A + log (h / k / ρ) / (h / k - ρ) with hκ
  have H := hasPVFP_words hc hT C 0 (-C) 0 [(κ, []), (n * (k / h), [1])] (by simp)
  convert H.congr (b := 0) (abs_pos.2 hc) fun t ht _ _ => ?_ using 1
  · simp [mwordInf_c1, mwordInf_c11, mwordInf_singleton hT]; ring
  · have r9 : i1J3Ratio (y t) 9 = h / k * (t + 1) := by
      simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
    have hd : t * (1 + t) ^ 2 * i1J3D (y t) 1 = C * ((t + 1)⁻¹ - (t + lkTb h D)⁻¹) * (t + 1) := by
      obtain ⟨M, hM⟩ : ∃ M, M = (t + 1) * h + D := ⟨_, rfl⟩
      have n1 : 0 < M := by rw [hM, add_mul, one_mul, add_assoc]; positivity
      have eT : t + lkTb h D = M / h := by rw [lkTb, hM]; field_simp; ring
      have eα : i1J3Alpha (y t) = t * (t + 1) * (u * (D + k) + h) / (D + k) := by
        simp [y, i1J3Alpha, i1UChart]; field_simp; ring
      have eβ : i1J3Beta (y t) = (t + 1) * (h + (D + k)) * M / (k * (D + k)) := by
        rw [hM]; simp [y, i1J3Beta, i1UChart]; field_simp; ring
      rw [show i1J3D (y t) 1 = -((y t 2 + y t 3) * (y t 2 + y t 3 + y t 4)) /
        (2 * (y t 1 + y t 2 + y t 3) ^ 2 * i1J3Alpha (y t) * i1J3Beta (y t)) from rfl, eα, eβ, hC,
        eT]
      simp only [y, i1UChart, Matrix.cons_val]
      field_simp
      rw [hM]
      ring
    have hN : i1J3N (y t) 9 (![1, 3, 7] j) = (κ + n * (k / h) * mword [1] t) / (t + 1) := by
      rw [i1J3N, ea t ht, er t ht, r9, log_mul hA.ne' (by positivity), log_pow,
        show t + 1 = t / 1 + 1 by simp, lk_log one_pos ht, mul_div_mul_right _ _ (by positivity),
        ← sub_mul, hκ]
      field_simp; ring
    change t * (t * (1 + t) ^ 2 * (i1J3D (y t) 1 * i1J3N (y t) 9 (![1, 3, 7] j))) = _
    rw [← mul_assoc (t * (1 + t) ^ 2), hd, hN]
    simp
    field_simp
    ring

end QED.ThreeLoopE
