/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLParam
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Poles escaping to infinity at parameter zero

For small parameter, a word containing one of the four escaping poles
gains a factor of the parameter in its HPL bound.
-/

public section

open Set Filter Topology MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

/-- Poles tending to infinity at parameter zero. -/
@[expose] def Escapes : I5C2Pole → Prop
  | .negInv | .negSubInv | .posImag | .negImag => True
  | .zero | .one | .aboveOne => False

theorem normFactor_le_four {s : ℝ} (hs : s ∈ Ioc 0 (1 / 2)) : normFactor s ≤ 4 := by
  have hs2 : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hs.1.le hs.2 2
  unfold normFactor
  rw [div_le_iff₀ (by nlinarith : 0 < 1 - s ^ 2)]
  nlinarith

theorem escaping_nonzero_shadow {a : I5C2Pole} (ha : Escapes a) :
    a.shadow ≠ Letter.zero := by
  cases a <;> simp_all [shadow, Escapes]

private theorem norm_sub_position_lower_escape {s v : ℝ} (hs : s ∈ Ioc 0 (1 / 2))
    (hv : v ∈ Ioo 0 1) {a : I5C2Pole} (ha : Escapes a) :
    s⁻¹ ≤ ‖(v : ℂ) - position s a‖ := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hv0 := hv.1
  cases a
  case zero | one | aboveOne => exact ha.elim
  case negInv =>
    rw [position, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add]
    have h : s⁻¹ ≤ (s ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    exact (h.trans (le_add_of_nonneg_left hv0.le)).trans (le_abs_self _)
  case negSubInv =>
    rw [position, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h : s⁻¹ ≤ (1 - s ^ 2) / s ^ 2 := by
      rw [← one_div, div_le_div_iff₀ hs0 (by positivity)]
      nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hs1)]
    rw [show (s ^ 2 - 1) / s ^ 2 = -((1 - s ^ 2) / s ^ 2) by ring, sub_neg_eq_add]
    exact (h.trans (le_add_of_nonneg_left hv0.le)).trans (le_abs_self _)
  case posImag =>
    have he : |((v : ℂ) - position s .posImag).im| = s⁻¹ := by
      simp only [position, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, Complex.ofReal_re,
        abs_neg, abs_of_nonneg (inv_nonneg.mpr hs0.le)]
    rw [← he]
    exact Complex.abs_im_le_norm _
  case negImag =>
    have he : |((v : ℂ) - position s .negImag).im| = s⁻¹ := by
      simp only [position, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, Complex.ofReal_re,
        neg_neg, abs_of_nonneg (inv_nonneg.mpr hs0.le)]
    rw [← he]
    exact Complex.abs_im_le_norm _

theorem norm_kernel_le_of_escaping {s v : ℝ} (hs : s ∈ Ioc 0 (1 / 2))
    (hv : v ∈ Ioo 0 1) {a : I5C2Pole} (ha : Escapes a) :
    ‖kernel s a v‖ ≤ 4 * s * a.shadow.kernel v := by
  rw [kernel, norm_inv]
  refine (inv_anti₀ (inv_pos.mpr hs.1) (norm_sub_position_lower_escape hs hv ha)).trans ?_
  rw [inv_inv]
  have h := mul_le_mul_of_nonneg_left (half_le_shadow_kernel a hv)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hs.1.le)
  linarith [hs.1]

theorem norm_iterated_le_of_escaping {s x : ℝ} (hs : s ∈ Ioc 0 (1 / 2))
    (hx : x ∈ Ioo 0 1) (w : List I5C2Pole) (hw : ∃ a ∈ w, Escapes a) :
    ‖iterated s w x‖ ≤ 4 ^ w.length * s * |hpl (w.map shadow) x| := by
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_lt (by norm_num)⟩
  induction w generalizing x with
  | nil => simp at hw
  | cons a w ih =>
    have hn : ¬AllZero ((a :: w).map shadow) := by
      obtain ⟨b, hb, hB⟩ := hw
      exact fun h => escaping_nonzero_shadow hB (h _ (List.mem_map_of_mem hb))
    rw [congrFun (iterated_cons_of_not_allZero hn s) x]
    have hb (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        ‖kernel s a t * iterated s w t‖ ≤
          (4 ^ (a :: w).length * s) * (a.shadow.kernel t * |hpl (w.map shadow) t|) := by
      have hk : 0 ≤ a.shadow.kernel t :=
        (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_shadow_kernel a ht)
      rw [norm_mul]
      rcases hw with ⟨b, hb, he⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · calc
          _ ≤ (4 * s * b.shadow.kernel t) * (4 ^ w.length * |hpl (w.map shadow) t|) :=
            mul_le_mul (norm_kernel_le_of_escaping hs ht he)
              (norm_iterated_le_of_normFactor_le hs' ht (normFactor_le_four hs) w)
              (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hs.1.le) hk)
          _ = _ := by rw [List.length_cons, pow_succ]; ring
      · have hk' := (norm_kernel_le hs' ht a).trans <|
          mul_le_mul_of_nonneg_right (normFactor_le_four hs) hk
        calc
          _ ≤ (4 * a.shadow.kernel t) * (4 ^ w.length * s * |hpl (w.map shadow) t|) :=
            mul_le_mul hk' (ih ht ⟨b, hb, he⟩) (norm_nonneg _) (by positivity)
          _ = _ := by rw [List.length_cons, pow_succ]; ring
    have H := intervalIntegral.norm_integral_le_of_norm_le hx.1.le
      (ae_of_all _ fun t ht => hb t ⟨ht.1, ht.2.trans_lt hx.2⟩)
      (intervalIntegrable_shadow_abs hx hn (4 ^ (a :: w).length * s))
    rw [intervalIntegral.integral_const_mul, intervalIntegral_shadow_abs hn hx] at H
    exact H

end QED.ThreeLoopD.I5C2Pole
