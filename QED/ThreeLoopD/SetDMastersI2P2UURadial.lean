/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UULine
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Radial chambers for the squared log-𝒰 moment

On each chamber one of (a/A,b/B,c/C) is the smallest. Ties have zero
measure. For the chamber where (a/A=r) is smallest, dilating the other
two variables by (r) gives the radial Jacobian (A r^2). The radial
integral and one affine integral are the elementary formulas in
`QED/ThreeLoopD/SetDMastersI2P2UULine.lean`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Function
open scoped ENNReal

namespace QED.ThreeLoopD

private theorem i2P2UU_scale_Ioi {k d : ℝ} (hk : 0 < k) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (k * d), f x = ∫⁻ x in Ioi d, ENNReal.ofReal k * f (k * x) := by
  have himg : (fun x : ℝ => k * x) '' Ioi d = Ioi (k * d) := by
    ext x
    constructor
    · rintro ⟨y, (hy : d < y), rfl⟩
      exact mul_lt_mul_of_pos_left hy hk
    · intro (hx : k * d < x)
      exact ⟨x / k, (lt_div_iff₀ hk).2 (by simpa only [mul_comm d k] using hx),
        mul_div_cancel₀ _ hk.ne'⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul k).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ hk.ne' h) f, abs_of_pos hk]

private theorem i2P2UU_cut_Ioi {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi a, (if b < x then f x else 0) = ∫⁻ x in Ioi b, f x := by
  change ∫⁻ x in Ioi a, (Ioi b).indicator f x = _
  rw [setLIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hab]

/-- Lower integral over three line parameters with independent lower bounds. -/
noncomputable def i2P2UULines (A B C : ℝ) (g : ℝ × ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ a in Ioi A, ∫⁻ b in Ioi B, ∫⁻ c in Ioi C, g (a, b, c)

private theorem i2P2UULines_add {A B C : ℝ} {f g : ℝ × ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    i2P2UULines A B C (fun p => f p + g p) =
      i2P2UULines A B C f + i2P2UULines A B C g := by
  unfold i2P2UULines
  have hm : Measurable fun p : (ℝ × ℝ) × ℝ => f (p.1.1, p.1.2, p.2) :=
    hf.comp (by fun_prop)
  have h := hm.lintegral_prod_right' (ν := volume.restrict (Ioi C))
  have h' := h.lintegral_prod_right' (ν := volume.restrict (Ioi B))
  have hadd₁ (a b : ℝ) :
      (∫⁻ c in Ioi C, f (a, b, c) + g (a, b, c)) =
        (∫⁻ c in Ioi C, f (a, b, c)) + ∫⁻ c in Ioi C, g (a, b, c) :=
    lintegral_add_left (hf.comp (by fun_prop)) _
  have hadd₂ (a : ℝ) :
      (∫⁻ b in Ioi B, (∫⁻ c in Ioi C, f (a, b, c)) + ∫⁻ c in Ioi C, g (a, b, c)) =
        (∫⁻ b in Ioi B, ∫⁻ c in Ioi C, f (a, b, c)) + ∫⁻ b in Ioi B, ∫⁻ c in Ioi C, g (a, b, c) :=
    lintegral_add_left (h.comp (show Measurable fun b : ℝ => (a, b) by fun_prop)) _
  simp_rw [hadd₁, hadd₂, lintegral_add_left h']

private theorem i2P2UULines_rotate {A B C : ℝ} {g : ℝ × ℝ × ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    i2P2UULines A B C g = i2P2UULines B C A (fun p => g (p.2.2, p.1, p.2.1)) := by
  unfold i2P2UULines
  have hm : Measurable fun p : (ℝ × ℝ) × ℝ => g (p.1.1, p.1.2, p.2) :=
    hg.comp (by fun_prop)
  have h := hm.lintegral_prod_right' (ν := volume.restrict (Ioi C))
  rw [lintegral_lintegral_swap (f := fun a b => ∫⁻ c in Ioi C, g (a, b, c)) h.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun b _ => ?_
  exact lintegral_lintegral_swap (f := fun a c => g (a, b, c))
    (hg.comp (by fun_prop)).aemeasurable

private noncomputable def i2P2UUChamber (A B C : ℝ) (g : ℝ × ℝ × ℝ → ℝ≥0∞)
    (p : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  if p.1 / A < p.2.1 / B ∧ p.1 / A < p.2.2 / C then g p else 0

private theorem measurable_i2P2UUChamber {A B C : ℝ} {g : ℝ × ℝ × ℝ → ℝ≥0∞}
    (hg : Measurable g) : Measurable (i2P2UUChamber A B C g) := by
  unfold i2P2UUChamber
  have mA : Measurable fun p : ℝ × ℝ × ℝ => p.1 / A := by fun_prop
  have mB : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 / B := by fun_prop
  have mC : Measurable fun p : ℝ × ℝ × ℝ => p.2.2 / C := by fun_prop
  exact hg.ite ((measurableSet_lt mA mB).inter (measurableSet_lt mA mC)) measurable_const

private theorem i2P2UU_ae_div_ne (u : ℝ) {v : ℝ} (hv : v ≠ 0) (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioi c), u ≠ x / v := by
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ ({u * v} : Set ℝ)ᶜ :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [ae_restrict_of_ae h] with x hx h'
  exact hx (mem_singleton_iff.mpr ((div_eq_iff hv).1 h'.symm))

private theorem i2P2UU_chambers_sum {A B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    {g : ℝ × ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    i2P2UULines A B C g =
      i2P2UULines A B C (i2P2UUChamber A B C g) +
      i2P2UULines B C A (i2P2UUChamber B C A (fun p => g (p.2.2, p.1, p.2.1))) +
      i2P2UULines C A B (i2P2UUChamber C A B (fun p => g (p.2.1, p.2.2, p.1))) := by
  let f1 := i2P2UUChamber A B C g
  let f2 := i2P2UUChamber B C A (fun p => g (p.2.2, p.1, p.2.1))
  let f3 := i2P2UUChamber C A B (fun p => g (p.2.1, p.2.2, p.1))
  let g2 (p : ℝ × ℝ × ℝ) := f2 (p.2.1, p.2.2, p.1)
  let g3 (p : ℝ × ℝ × ℝ) := f3 (p.2.2, p.1, p.2.1)
  have mf1 : Measurable f1 := measurable_i2P2UUChamber hg
  have mf2 : Measurable f2 := measurable_i2P2UUChamber (hg.comp (by fun_prop))
  have mf3 : Measurable f3 := measurable_i2P2UUChamber (hg.comp (by fun_prop))
  have mg2 : Measurable g2 := mf2.comp (by fun_prop)
  have mg3 : Measurable g3 := mf3.comp (by fun_prop)
  change _ = i2P2UULines A B C f1 + i2P2UULines B C A f2 + i2P2UULines C A B f3
  have h2 : i2P2UULines A B C g2 = i2P2UULines B C A f2 := i2P2UULines_rotate mg2
  have h3 : i2P2UULines A B C g3 = i2P2UULines C A B f3 :=
    (i2P2UULines_rotate mg3).trans (i2P2UULines_rotate (mg3.comp (by fun_prop)))
  rw [← h2, ← h3, ← i2P2UULines_add mf1,
    ← i2P2UULines_add (show Measurable fun p => f1 p + g2 p from mf1.add mg2)]
  unfold i2P2UULines
  refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  apply lintegral_congr_ae
  filter_upwards [i2P2UU_ae_div_ne (a / A) hB.ne' B] with b hab
  apply lintegral_congr_ae
  filter_upwards [i2P2UU_ae_div_ne (a / A) hC.ne' C,
    i2P2UU_ae_div_ne (b / B) hC.ne' C] with c hac hbc
  unfold f1 g2 g3 f2 f3 i2P2UUChamber
  rcases hab.lt_or_gt with h₁ | h₁
  · rcases hac.lt_or_gt with h₂ | h₂
    · simp [h₁, h₂, not_lt_of_gt h₁, not_lt_of_gt h₂]
    · have h₃ := h₂.trans h₁
      simp [h₁, h₂, h₃, not_lt_of_gt h₁, not_lt_of_gt h₂]
  · rcases hbc.lt_or_gt with h₂ | h₂
    · simp [h₁, h₂, not_lt_of_gt h₁, not_lt_of_gt h₂]
    · have h₃ := h₂.trans h₁
      simp [h₁, h₂, h₃, not_lt_of_gt h₁, not_lt_of_gt h₂]

private theorem i2P2UU_chamber_scale {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (g : ℝ × ℝ × ℝ → ℝ≥0∞) :
    i2P2UULines A B C (i2P2UUChamber A B C g) =
      ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (A * r ^ 2) *
        ∫⁻ b in Ioi B, ∫⁻ c in Ioi C, g (A * r, r * b, r * c) := by
  unfold i2P2UULines
  rw [← mul_one A, i2P2UU_scale_Ioi hA]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 1 < r) => ?_
  have hr0 := zero_lt_one.trans hr
  have hA' : A * 1 = A := mul_one A
  simp only [hA', i2P2UUChamber]
  have e : ∀ b c : ℝ, ((A * r) / A < b / B ∧ (A * r) / A < c / C) =
      (r * B < b ∧ r * C < c) := by
    intros
    rw [mul_div_cancel_left₀ _ hA.ne', lt_div_iff₀ hB, lt_div_iff₀ hC]
  simp_rw [e]
  have hcut : (∫⁻ b in Ioi B, ∫⁻ c in Ioi C,
      if r * B < b ∧ r * C < c then g (A * r, b, c) else 0) =
      ∫⁻ b in Ioi (r * B), ∫⁻ c in Ioi (r * C), g (A * r, b, c) := by
    have hB' : B ≤ r * B := by nlinarith [mul_pos (sub_pos.mpr hr) hB]
    have hC' : C ≤ r * C := by nlinarith [mul_pos (sub_pos.mpr hr) hC]
    rw [← i2P2UU_cut_Ioi hB']
    refine setLIntegral_congr_fun measurableSet_Ioi fun b _ => ?_
    by_cases h : r * B < b
    · simp only [h, true_and, ite_true]
      exact i2P2UU_cut_Ioi hC' _
    · simp [h]
  rw [hcut]
  rw [i2P2UU_scale_Ioi hr0]
  simp_rw [i2P2UU_scale_Ioi (d := C) hr0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hA.le,
    ← ENNReal.ofReal_mul (mul_nonneg hA.le hr0.le)]
  congr 1
  ring

/-- Two remaining line parameters after the radial and affine integrals. -/
noncomputable def i2P2UUBoundary (A B C : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal A * ∫⁻ b in Ioi B,
    ENNReal.ofReal ((log (A * b + (A + b) * C) ^ 2 + 6 * log (A * b + (A + b) * C) + 14) /
      ((A + b) * (A * b + (A + b) * C)))

private noncomputable def i2P2UUThree (p : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (log (p.1 * p.2.1 + p.2.1 * p.2.2 + p.2.2 * p.1) ^ 2 /
    (p.1 * p.2.1 + p.2.1 * p.2.2 + p.2.2 * p.1) ^ 2)

private theorem i2P2UU_chamber_value {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    i2P2UULines A B C (i2P2UUChamber A B C i2P2UUThree) = i2P2UUBoundary A B C := by
  rw [i2P2UU_chamber_scale hA hB hC]
  have hm : Measurable (Function.uncurry fun r b : ℝ => ∫⁻ c in Ioi C,
      ENNReal.ofReal (A * r ^ 2) * i2P2UUThree (A * r, r * b, r * c)) := by
    have h : Measurable fun p : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (A * p.1.1 ^ 2) *
          i2P2UUThree (A * p.1.1, p.1.1 * p.1.2, p.1.1 * p.2) := by
      unfold i2P2UUThree
      fun_prop
    exact h.lintegral_prod_right'
  have hpush : (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (A * r ^ 2) *
      ∫⁻ b in Ioi B, ∫⁻ c in Ioi C, i2P2UUThree (A * r, r * b, r * c)) =
      ∫⁻ r in Ioi (1 : ℝ), ∫⁻ b in Ioi B, ∫⁻ c in Ioi C,
        ENNReal.ofReal (A * r ^ 2) * i2P2UUThree (A * r, r * b, r * c) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun b _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hpush, lintegral_lintegral_swap hm.aemeasurable]
  unfold i2P2UUBoundary
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun b (hb : B < b) => ?_
  have hb0 := hB.trans hb
  have hm' : Measurable (Function.uncurry fun r c : ℝ =>
      ENNReal.ofReal (A * r ^ 2) * i2P2UUThree (A * r, r * b, r * c)) := by
    unfold i2P2UUThree Function.uncurry
    fun_prop
  rw [lintegral_lintegral_swap hm'.aemeasurable, ← i2P2UU_lintegral_lastLine hA hb0 hC,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun c (hc : C < c) => ?_
  have hc0 := hC.trans hc
  have hU : 0 < A * b + (A + b) * c := by positivity
  rw [← i2P2UU_lintegral_radial hU, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 1 < r) => ?_
  have hr0 := zero_lt_one.trans hr
  unfold i2P2UUThree
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA.le]
  have e : (A * r) * (r * b) + (r * b) * (r * c) + (r * c) * (A * r) =
      r ^ 2 * (A * b + (A + b) * c) := by ring
  simp only [e]
  congr 1
  field_simp [hr0.ne', hU.ne']

/-- The three line integrations split into cyclic boundary terms. -/
theorem i2P2UU_split_lines {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    i2P2UULines A B C (fun p => ENNReal.ofReal
      (log (p.1 * p.2.1 + p.2.1 * p.2.2 + p.2.2 * p.1) ^ 2 /
        (p.1 * p.2.1 + p.2.1 * p.2.2 + p.2.2 * p.1) ^ 2)) =
      i2P2UUBoundary A B C + i2P2UUBoundary B C A + i2P2UUBoundary C A B := by
  change i2P2UULines A B C i2P2UUThree = _
  have hm : Measurable i2P2UUThree := by unfold i2P2UUThree; fun_prop
  have e1 : (fun p : ℝ × ℝ × ℝ => i2P2UUThree (p.2.2, p.1, p.2.1)) = i2P2UUThree := by
    funext p
    have e : p.2.2 * p.1 + p.1 * p.2.1 + p.2.1 * p.2.2 =
        p.1 * p.2.1 + p.2.1 * p.2.2 + p.2.2 * p.1 := by ring
    simp only [i2P2UUThree, e]
  have e2 : (fun p : ℝ × ℝ × ℝ => i2P2UUThree (p.2.1, p.2.2, p.1)) = i2P2UUThree := by
    funext p
    have e : p.2.1 * p.2.2 + p.2.2 * p.1 + p.1 * p.2.1 =
        p.1 * p.2.1 + p.2.1 * p.2.2 + p.2.2 * p.1 := by ring
    simp only [i2P2UUThree, e]
  rw [i2P2UU_chambers_sum hB hC hm, e1, e2, i2P2UU_chamber_value hA hB hC,
    i2P2UU_chamber_value hB hC hA, i2P2UU_chamber_value hC hA hB]

end QED.ThreeLoopD
