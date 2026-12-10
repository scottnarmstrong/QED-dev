/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterWordUniform

/-!
# Set (e), master I₄: stability at a singular initial endpoint

The singular letter stays fixed. A uniform change of at most E in
each remaining kernel changes a word by at most a constant times
E times the square root of the integration endpoint.
-/

@[expose] public section

open Set Real QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α β : Type*} [DecidableEq α]

private theorem i4_outer_word_step_integrable {K : α → ℝ → ℝ} {a e : α}
    (hzero : ∀ t, K a t = t⁻¹) (hcont : ∀ k, ContinuousOn (K k) (Ioo 0 1))
    (hbounded : ∀ k ≠ a, ∀ b : ℝ, b < 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) b, |K k t| ≤ M)
    {w : List α} (hw : ¬ I4OuterWordZeros a (e :: w)) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IntervalIntegrable (fun t => K e t * i4OuterWord K a w t) MeasureTheory.volume 0 x := by
  let F : Unit → α → ℝ → ℝ := fun _ => K
  have hZ : ∀ u ∈ (univ : Set Unit), ∀ t, F u a t = t⁻¹ := fun _ _ => hzero
  have hB : ∀ k ≠ a, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ (univ : Set Unit), ∀ t ∈ Ioc (0 : ℝ) x, |F u k t| ≤ M := by
    intro k hk
    obtain ⟨M, hM, h⟩ := hbounded k hk x hx.2
    exact ⟨M, hM, fun _ _ => h⟩
  have hc : ContinuousOn (i4OuterWord K a w) (Ioo 0 1) := by
    cases w with
    | nil => exact continuousOn_const
    | cons k w =>
      exact fun t ht =>
        (i4_hasDerivAt_outer_word_cons hzero hcont hbounded k w ht).continuousAt.continuousWithinAt
  have hct := (hcont e).mul hc
  by_cases he : e = a
  · subst e
    have h' : ¬ I4OuterWordZeros a w := fun h =>
      hw (i4_outer_word_zeros_cons.mpr ⟨rfl, h⟩)
    obtain ⟨C, hC, h⟩ := i4_outer_word_bound_uniform hx.2 hZ hB h'
    refine intervalIntegrable_of_le_rpow hx.1.le hx.2 hct (K := C) fun t ht => ?_
    rw [hzero, abs_mul, abs_of_pos (inv_pos.mpr ht.1)]
    calc
      _ ≤ t⁻¹ * (C * t ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h () (mem_univ _) t ht) (inv_nonneg.mpr ht.1.le)
      _ = C * t ^ (-(1 / 2) : ℝ) := by
        rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub_one ht.1.ne']
        ring
  · obtain ⟨C, hC, h⟩ := i4_outer_word_bound_uniform_inv hx.2 hZ hB w
    obtain ⟨M, hM, hK⟩ := hB e he
    refine intervalIntegrable_of_le_rpow hx.1.le hx.2 hct (K := M * C) fun t ht => ?_
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hK () (mem_univ _) t ht) (h () (mem_univ _) t ht) (abs_nonneg _) hM

private theorem i4_outer_stability_integral_error {C : ℝ} {t : ℝ} (ht : t ∈ Ioo 0 1)
    {f : ℝ → ℝ} (h : ∀ x ∈ Ioc (0 : ℝ) t, |f x| ≤ C * x ^ (-(1 / 2) : ℝ)) :
    |∫ x in (0 : ℝ)..t, f x| ≤ 2 * C * t ^ (1 / 2 : ℝ) := by
  have H := abs_integral_le_of_le_rpow ht.1.le (show (-1 : ℝ) < -(1 / 2) by norm_num) h
  norm_num at H
  convert H using 1
  ring

theorem i4_outer_word_difference_uniform {K L : β → α → ℝ → ℝ} {a : α}
    {U : Set β} {b : ℝ} (hb : b < 1)
    (hK₀ : ∀ u ∈ U, ∀ t, K u a t = t⁻¹) (hL₀ : ∀ u ∈ U, ∀ t, L u a t = t⁻¹)
    (hKc : ∀ u ∈ U, ∀ e, ContinuousOn (K u e) (Ioo 0 1))
    (hLc : ∀ u ∈ U, ∀ e, ContinuousOn (L u e) (Ioo 0 1))
    (hKb : ∀ e ≠ a, ∀ B : ℝ, B < 1 → ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) B, |K u e t| ≤ M)
    (hLb : ∀ e ≠ a, ∀ B : ℝ, B < 1 → ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) B, |L u e t| ≤ M)
    {E : β → ℝ} (hE : ∀ u ∈ U, 0 ≤ E u)
    (hKL : ∀ u ∈ U, ∀ e ≠ a, ∀ t ∈ Ioc (0 : ℝ) b, |K u e t - L u e t| ≤ E u)
    (w : List α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |i4OuterWord (K u) a w t - i4OuterWord (L u) a w t| ≤ C * E u * t ^ (1 / 2 : ℝ) := by
  classical
  by_cases hw : I4OuterWordZeros a w
  · exact ⟨0, le_rfl, fun u hu t ht => by
      simp only [i4_outer_word_of_zeros hw, sub_self, abs_zero, zero_mul, le_refl]⟩
  induction w with
  | nil => exact (hw (i4_outer_word_zeros_nil a)).elim
  | cons e w ih =>
    have hdiff : ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
        |i4OuterWord (K u) a w t - i4OuterWord (L u) a w t| ≤ D * E u * t ^ (1 / 2 : ℝ) := by
      by_cases hw' : I4OuterWordZeros a w
      · exact ⟨0, le_rfl, fun u hu t ht => by
          simp only [i4_outer_word_of_zeros hw', sub_self, abs_zero, zero_mul, le_refl]⟩
      · exact ih hw'
    obtain ⟨D, hD, hD'⟩ := hdiff
    have hKb' (e' : α) (he' : e' ≠ a) := hKb e' he' b hb
    have hdiff' : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
        |K u e t * i4OuterWord (K u) a w t - L u e t * i4OuterWord (L u) a w t| ≤
          C * E u * t ^ (-(1 / 2) : ℝ) := by
      by_cases he : e = a
      · subst e
        refine ⟨D, hD, fun u hu t ht => ?_⟩
        rw [hK₀ u hu, hL₀ u hu, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht.1)]
        calc
          _ ≤ t⁻¹ * (D * E u * t ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hD' u hu t ht) (inv_nonneg.mpr ht.1.le)
          _ = D * E u * t ^ (-(1 / 2) : ℝ) := by
            rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub_one ht.1.ne']
            ring
      · obtain ⟨B, hB, hB'⟩ := hLb e he b hb
        obtain ⟨A, hA, hA'⟩ := i4_outer_word_bound_uniform_inv hb hK₀ hKb' w
        refine ⟨A + B * D, add_nonneg hA (mul_nonneg hB hD), fun u hu t ht => ?_⟩
        let F := i4OuterWord (K u) a w t
        let G := i4OuterWord (L u) a w t
        change |K u e t * F - L u e t * G| ≤ _
        rw [show K u e t * F - L u e t * G =
          (K u e t - L u e t) * F + L u e t * (F - G) by ring]
        have hr : t ^ (1 / 2 : ℝ) ≤ t ^ (-(1 / 2) : ℝ) :=
          rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hb.le) (by norm_num)
        calc
          _ ≤ |K u e t - L u e t| * |F| + |L u e t| * |F - G| := by
            simpa only [abs_mul] using abs_add_le ((K u e t - L u e t) * F) (L u e t * (F - G))
          _ ≤ E u * (A * t ^ (-(1 / 2) : ℝ)) + B * (D * E u * t ^ (-(1 / 2) : ℝ)) :=
            add_le_add (mul_le_mul (hKL u hu e he t ht) (hA' u hu t ht) (abs_nonneg _) (hE u hu))
              (mul_le_mul (hB' u hu t ht) ((hD' u hu t ht).trans
                (mul_le_mul_of_nonneg_left hr (mul_nonneg hD (hE u hu)))) (abs_nonneg _) hB)
          _ = _ := by ring
    obtain ⟨C, hC, hC'⟩ := hdiff'
    refine ⟨2 * C, by positivity, fun u hu t ht => ?_⟩
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hb⟩
    have hKI := i4_outer_word_step_integrable (hK₀ u hu) (hKc u hu)
      (fun e he B hB => by
        obtain ⟨M, hM, h⟩ := hKb e he B hB
        exact ⟨M, hM, h u hu⟩) hw ht'
    have hLI := i4_outer_word_step_integrable (hL₀ u hu) (hLc u hu)
      (fun e he B hB => by
        obtain ⟨M, hM, h⟩ := hLb e he B hB
        exact ⟨M, hM, h u hu⟩) hw ht'
    rw [i4OuterWord, i4OuterWord, ite_eq_right hw, ite_eq_right hw,
      ← intervalIntegral.integral_sub hKI hLI]
    simpa only [mul_assoc] using
      i4_outer_stability_integral_error ht' (fun x hx => hC' u hu x ⟨hx.1, hx.2.trans ht.2⟩)

end QED.ThreeLoopE

end
