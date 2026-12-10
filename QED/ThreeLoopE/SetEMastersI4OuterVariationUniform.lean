/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterWordUniform
public import QED.ThreeLoopE.SetEMastersI4OuterWordVariation

/-!
# Set (e), master I₄: bounds on the moving-root variation

At the starting endpoint, deletion coefficients vanish whenever the
remaining word consists of starting letters. Their variation when the
first endpoint moves from zero to the current argument is linear in
that argument. Together these give the square-root majorant.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

variable {α β : Type*}

private theorem i4_abs_add_mul_bound {u v c d t : ℝ} (hu : |u| ≤ c * t) (hv : |v| ≤ d * t) :
    |u + v| ≤ (c + d) * t := by
  rw [add_mul]
  exact (abs_add_le u v).trans (add_le_add hu hv)

private theorem i4_outer_gap_mul_bound {u v : ℝ} {M N C t : ℝ}
    (hu : |u| ≤ M) (hv : |v| ≤ N) (hC : 0 ≤ M + N) {q : ℝ} (hq : |q| ≤ C * t) :
    |(u - v) * q| ≤ ((M + N) * C) * t := by
  rw [abs_mul, mul_assoc]
  refine mul_le_mul ?_ hq (abs_nonneg _) hC
  exact (show |u - v| ≤ |u| + |v| by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le u 0 v).trans (add_le_add hu hv)

private theorem i4_outer_gap_sum_bound_full {l : β → α → α → ℝ} {F : β → List α → ℝ → ℝ}
    {U : Set β} {b : ℝ}
    (hl : ∀ a d, ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ U, |l u a d| ≤ M)
    (hF : ∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |F u w t| ≤ C * t ^ (1 / 2 : ℝ))
    (s p : α) (w : List α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |i4OuterWordGapSum (l u) s p (F u) w t| ≤ C * t ^ (1 / 2 : ℝ) := by
  induction w generalizing F p with
  | nil => exact ⟨0, le_rfl, fun _ _ _ _ => by simp [i4OuterWordGapSum]⟩
  | cons a w ih =>
    obtain ⟨M, hM, h₁⟩ := hl p a
    obtain ⟨N, hN, h₂⟩ := hl (w.headD s) a
    obtain ⟨C, hC, h₃⟩ := hF w
    obtain ⟨D, hD, h₄⟩ := ih (fun w => hF (a :: w)) a
    refine ⟨(M + N) * C + D, by positivity, fun u hu t ht => ?_⟩
    rw [i4OuterWordGapSum]
    exact i4_abs_add_mul_bound
      (i4_outer_gap_mul_bound (h₁ u hu) (h₂ u hu) (add_nonneg hM hN) (h₃ u hu t ht))
      (h₄ u hu t ht)

theorem i4_outer_gap_sum_bound_at_start {l : β → α → α → ℝ}
    {F : β → List α → ℝ → ℝ} {U : Set β} {b : ℝ} {s : α}
    (hl : ∀ a d, ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ U, |l u a d| ≤ M)
    (hF : ∀ w, ¬ I4OuterWordZeros s w → ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b, |F u w t| ≤ C * t ^ (1 / 2 : ℝ))
    (w : List α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |i4OuterWordGapSum (l u) s s (F u) w t| ≤ C * t ^ (1 / 2 : ℝ) := by
  classical
  induction w generalizing F with
  | nil => exact ⟨0, le_rfl, fun _ _ _ _ => by simp [i4OuterWordGapSum]⟩
  | cons a w ih =>
    have hhead : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
        |(l u s a - l u (w.headD s) a) * F u w t| ≤ C * t ^ (1 / 2 : ℝ) := by
      by_cases hw : I4OuterWordZeros s w
      · have he : w.headD s = s := by
          cases w with
          | nil => rfl
          | cons d w => exact (i4_outer_word_zeros_cons.mp hw).1
        exact ⟨0, le_rfl, fun _ _ _ _ => by simp only [he, sub_self, zero_mul, abs_zero, le_refl]⟩
      · obtain ⟨M, hM, h₁⟩ := hl s a
        obtain ⟨N, hN, h₂⟩ := hl (w.headD s) a
        obtain ⟨C, hC, h₃⟩ := hF w hw
        exact ⟨(M + N) * C, by positivity, fun u hu t ht =>
          i4_outer_gap_mul_bound (h₁ u hu) (h₂ u hu) (add_nonneg hM hN) (h₃ u hu t ht)⟩
    have htail : ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
        |i4OuterWordGapSum (l u) s a (fun v => F u (a :: v)) w t| ≤ D * t ^ (1 / 2 : ℝ) := by
      by_cases ha : a = s
      · subst a
        exact ih (fun v hv => hF (s :: v) (fun h => hv (i4_outer_word_zeros_cons.mp h).2))
      · exact i4_outer_gap_sum_bound_full hl
          (fun v => hF (a :: v) (fun h => ha (i4_outer_word_zeros_cons.mp h).1)) s a w
    obtain ⟨C, hC, h₁⟩ := hhead
    obtain ⟨D, hD, h₂⟩ := htail
    refine ⟨C + D, add_nonneg hC hD, fun u hu t ht => ?_⟩
    rw [i4OuterWordGapSum]
    exact i4_abs_add_mul_bound (h₁ u hu t ht) (h₂ u hu t ht)

theorem i4_outer_word_variation_bound_uniform {r v : β → α → ℝ}
    {F : β → List α → ℝ → ℝ} {U : Set β} {b : ℝ} {s : α}
    (hl : ∀ a d, ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ U, |i4OuterGapVariation (r u) (v u) a d| ≤ M)
    (hd : ∀ a, ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |-(v u a) * (t - r u a)⁻¹ - i4OuterGapVariation (r u) (v u) s a| ≤ M * t)
    (hF : ∀ w, ¬ I4OuterWordZeros s w → ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b, |F u w t| ≤ C * t ^ (1 / 2 : ℝ))
    (hA : ∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |F u w t| ≤ C * t ^ (-(1 / 2) : ℝ))
    (w : List α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ t ∈ Ioc (0 : ℝ) b,
      |i4OuterWordVariation (r u) (v u) s (F u) w t| ≤ C * t ^ (1 / 2 : ℝ) := by
  cases w with
  | nil => exact ⟨0, le_rfl, fun _ _ _ _ => by simp [i4OuterWordVariation]⟩
  | cons a w =>
    obtain ⟨M, hM, h₁⟩ := hd a
    obtain ⟨C, hC, h₂⟩ := hA w
    obtain ⟨D, hD, h₃⟩ := i4_outer_gap_sum_bound_at_start hl hF (a :: w)
    refine ⟨M * C + D, by positivity, fun u hu t ht => ?_⟩
    have he : i4OuterWordVariation (r u) (v u) s (F u) (a :: w) t =
        (-(v u a) * (t - r u a)⁻¹ - i4OuterGapVariation (r u) (v u) s a) * F u w t +
          i4OuterWordGapSum (i4OuterGapVariation (r u) (v u)) s s (F u) (a :: w) t := by
      simp only [i4OuterWordVariation, i4OuterWordGapSum]
      ring
    rw [he]
    refine i4_abs_add_mul_bound ?_ (h₃ u hu t ht)
    rw [abs_mul]
    calc
      _ ≤ (M * t) * (C * t ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul (h₁ u hu t ht) (h₂ u hu t ht) (abs_nonneg _) (mul_nonneg hM ht.1.le)
      _ = (M * C) * (t * t ^ (-(1 / 2) : ℝ)) := by ring
      _ = (M * C) * t ^ (1 / 2 : ℝ) := by
        congr 1
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht.1]
        norm_num

end QED.ThreeLoopE

end
