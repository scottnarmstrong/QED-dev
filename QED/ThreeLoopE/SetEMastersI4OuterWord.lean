/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCalculus
import QED.Polylog.HPLLowWeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Set (e), master I₄: iterated integrals with a logarithmic basepoint

Besides the ordinary harmonic letters, the reciprocal and ray
coordinates have moving affine poles and a quadratic factor. On
each open interval only the starting pole can be unbounded near
the basepoint. The all-zero word records the logarithmic convention.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- Every letter of the word is the basepoint letter. -/
def I4OuterWordZeros (z : α) (w : List α) : Prop := ∀ a ∈ w, a = z

instance (z : α) (w : List α) : Decidable (I4OuterWordZeros z w) :=
  inferInstanceAs (Decidable (∀ a ∈ w, a = z))

omit [DecidableEq α] in
@[simp] theorem i4_outer_word_zeros_nil (z : α) : I4OuterWordZeros z [] := by
  simp [I4OuterWordZeros]

omit [DecidableEq α] in
@[simp] theorem i4_outer_word_zeros_cons {z a : α} {w : List α} :
    I4OuterWordZeros z (a :: w) ↔ a = z ∧ I4OuterWordZeros z w := by
  simp [I4OuterWordZeros]

/-- Iterated integral with the all-zero logarithmic convention at zero. -/
noncomputable def i4OuterWord (K : α → ℝ → ℝ) (z : α) : List α → ℝ → ℝ
  | [], _ => 1
  | a :: w, x =>
    if I4OuterWordZeros z (a :: w) then log x ^ (w.length + 1) / ((w.length + 1).factorial : ℝ)
    else ∫ t in (0 : ℝ)..x, K a t * i4OuterWord K z w t

theorem i4_outer_word_of_zeros {K : α → ℝ → ℝ} {z : α} {w : List α}
    (hw : I4OuterWordZeros z w) (x : ℝ) :
    i4OuterWord K z w x = log x ^ w.length / (w.length.factorial : ℝ) := by
  cases w with
  | nil => simp [i4OuterWord]
  | cons a w => simp only [i4OuterWord, ite_eq_left hw, List.length_cons]

private theorem i4_outer_word_zero_bound {K : α → ℝ → ℝ} {z : α} {w : List α}
    (hw : I4OuterWordZeros z w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, |i4OuterWord K z w t| ≤ C * t ^ (-δ) := by
  obtain ⟨C, hC, h⟩ := abs_log_pow_le w.length hδ
  refine ⟨C, hC, fun t ht => ?_⟩
  rw [i4_outer_word_of_zeros hw, abs_div, abs_pow, Nat.abs_cast]
  exact (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans (h t ht)

section Calculus

variable {K : α → ℝ → ℝ} {z : α}
variable (hz : ∀ t, K z t = t⁻¹)
variable (hc : ∀ a, ContinuousOn (K a) (Ioo 0 1))
variable (hb : ∀ a ≠ z, ∀ b : ℝ, b < 1 →
  ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) b, |K a t| ≤ M)

include hz hb in
private theorem i4_outer_word_integrand_bound {a : α} {w : List α}
    (hW : ¬I4OuterWordZeros z w → ∀ b < (1 : ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) b, |i4OuterWord K z w t| ≤ C * t ^ (1 / 2 : ℝ))
    (ha : ¬I4OuterWordZeros z (a :: w)) {b : ℝ} (hB : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioc (0 : ℝ) b, |K a t * i4OuterWord K z w t| ≤ C * t ^ (-(1 / 2) : ℝ) := by
  by_cases hw : I4OuterWordZeros z w
  · have ha' : a ≠ z := fun e => ha (i4_outer_word_zeros_cons.2 ⟨e, hw⟩)
    obtain ⟨M, hM, h⟩ := hb a ha' b hB
    obtain ⟨C, hC, hh⟩ := i4_outer_word_zero_bound (K := K) hw
      (show (0 : ℝ) < 1 / 2 by norm_num)
    refine ⟨M * C, mul_nonneg hM hC, fun t ht => ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (h t ht) (hh t ⟨ht.1, ht.2.trans hB.le⟩) (abs_nonneg _) hM
  · obtain ⟨C, hC, h⟩ := hW hw b hB
    by_cases ha' : a = z
    · subst a
      refine ⟨C, hC, fun t ht => ?_⟩
      rw [hz, abs_mul, abs_of_pos (inv_pos.2 ht.1)]
      calc
        t⁻¹ * |i4OuterWord K z w t| ≤ t⁻¹ * (C * t ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h t ht) (inv_nonneg.mpr ht.1.le)
        _ = C * t ^ (-(1 / 2) : ℝ) := by
          rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, rpow_sub_one ht.1.ne']
          ring
    · obtain ⟨M, hM, hh⟩ := hb a ha' b hB
      refine ⟨M * C, mul_nonneg hM hC, fun t ht => ?_⟩
      rw [abs_mul, mul_assoc]
      refine mul_le_mul (hh t ht) ((h t ht).trans (mul_le_mul_of_nonneg_left ?_ hC))
        (abs_nonneg _) hM
      exact rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hB.le) (by norm_num)

include hz hc hb

private theorem i4_outer_word_deriv_nonzero {a : α} {w : List α}
    (hC : ContinuousOn (i4OuterWord K z w) (Ioo 0 1))
    (hW : ¬I4OuterWordZeros z w → ∀ b < (1 : ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) b, |i4OuterWord K z w t| ≤ C * t ^ (1 / 2 : ℝ))
    (ha : ¬I4OuterWordZeros z (a :: w)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i4OuterWord K z (a :: w)) (K a x * i4OuterWord K z w x) x := by
  obtain ⟨C, _, h⟩ := i4_outer_word_integrand_bound hz hb hW ha hx.2
  have hh := (hc a).mul hC
  have hI := intervalIntegrable_of_le_rpow hx.1.le hx.2 hh h
  have hD := intervalIntegral.integral_hasDerivAt_right hI
    (hh.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hh.continuousAt (isOpen_Ioo.mem_nhds hx))
  refine hD.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [i4OuterWord, ite_eq_right ha, Pi.mul_apply]

private theorem i4_outer_word_calc (w : List α) :
    ContinuousOn (i4OuterWord K z w) (Ioo 0 1) ∧
      (¬I4OuterWordZeros z w → ∀ b < (1 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ Ioc (0 : ℝ) b, |i4OuterWord K z w t| ≤ C * t ^ (1 / 2 : ℝ)) := by
  induction w with
  | nil => exact ⟨continuousOn_const, fun h => (h (i4_outer_word_zeros_nil z)).elim⟩
  | cons a w ih =>
    by_cases ha : I4OuterWordZeros z (a :: w)
    · refine ⟨?_, fun h => (h ha).elim⟩
      rw [show i4OuterWord K z (a :: w) = fun t =>
          log t ^ (w.length + 1) / ((w.length + 1).factorial : ℝ) from
        funext (i4_outer_word_of_zeros ha)]
      exact ((continuousOn_log.mono fun _ ht => ht.1.ne').pow _).div_const _
    · refine ⟨fun x hx =>
        (i4_outer_word_deriv_nonzero hz hc hb ih.1 ih.2 ha hx).continuousAt.continuousWithinAt,
        fun _ b hB => ?_⟩
      obtain ⟨C, hC, h⟩ := i4_outer_word_integrand_bound hz hb ih.2 ha hB
      refine ⟨2 * C, by positivity, fun t ht => ?_⟩
      have hh := abs_integral_le_of_le_rpow ht.1.le
        (show (-1 : ℝ) < -(1 / 2) by norm_num)
        (K := C) (g := fun u => K a u * i4OuterWord K z w u)
        (fun u hu => h u ⟨hu.1, hu.2.trans ht.2⟩)
      simp only [i4OuterWord, ite_eq_right ha]
      norm_num at hh
      convert hh using 1
      ring

theorem i4_hasDerivAt_outer_word_cons (a : α) (w : List α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (i4OuterWord K z (a :: w)) (K a x * i4OuterWord K z w x) x := by
  by_cases h : I4OuterWordZeros z (a :: w)
  · obtain ⟨ha, hw⟩ := i4_outer_word_zeros_cons.1 h
    subst a
    rw [show i4OuterWord K z (z :: w) = fun t =>
        log t ^ (w.length + 1) / ((w.length + 1).factorial : ℝ) from
      funext (i4_outer_word_of_zeros h)]
    refine (((hasDerivAt_log hx.1.ne').pow (w.length + 1)).div_const _).congr_deriv ?_
    rw [hz, i4_outer_word_of_zeros hw, Nat.factorial_succ]
    push_cast
    field_simp [hx.1.ne']
  · obtain ⟨hC, hW⟩ := i4_outer_word_calc hz hc hb w
    exact i4_outer_word_deriv_nonzero hz hc hb hC hW h hx

theorem i4_outer_word_bound_zero {w : List α} (hw : ¬I4OuterWordZeros z w)
    {b : ℝ} (hB : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) b, |i4OuterWord K z w t| ≤ C * t ^ (1 / 2 : ℝ) :=
  (i4_outer_word_calc hz hc hb w).2 hw b hB

theorem i4_outer_word_tendsto_zero {w : List α} (hw : ¬I4OuterWordZeros z w) :
    Tendsto (i4OuterWord K z w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, h⟩ := (i4_outer_word_calc hz hc hb w).2 hw (1 / 2) (by norm_num)
  exact tendsto_zero_of_abs_le_rpow (by norm_num) (by norm_num) h

end Calculus

end QED.ThreeLoopE

end
