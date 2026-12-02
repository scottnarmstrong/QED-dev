/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I8Fibers
public import QED.ThreeLoopD.SetDMastersI8Ang

/-!
# Reflection of the on-shell I₈ angular integral

Averaging the two complex inverse propagators at opposite angles
produces the real denominator used in `i8Ang`.
-/

public section

open MeasureTheory Set Complex

namespace QED.ThreeLoopD

private theorem i8Rate_norm_ge (t z : ℝ) : t ≤ ‖d8I8Rate (t, z)‖ := by
  simpa only [d8I8Rate_re] using re_le_norm (d8I8Rate (t, z))

private theorem i8Rate_ne {t : ℝ} (ht : 0 < t) (z : ℝ) : d8I8Rate (t, z) ≠ 0 := by
  intro h
  have H := congrArg Complex.re h
  rw [d8I8Rate_re, zero_re] at H
  exact ht.ne' H

private theorem i8_inverse_reflect {t : ℝ} (ht : 0 < t) (z : ℝ) :
    (d8I8Rate (t, z))⁻¹ + (d8I8Rate (t, -z))⁻¹ = 2 / ((t + 4 * z ^ 2 : ℝ) : ℂ) := by
  have h := i8Rate_ne ht z
  have h' := i8Rate_ne ht (-z)
  have he : d8I8Rate (t, z) + d8I8Rate (t, -z) = 2 * t := by
    unfold d8I8Rate
    push_cast
    ring
  have hmul : d8I8Rate (t, z) * d8I8Rate (t, -z) =
      (t : ℂ) * ((t + 4 * z ^ 2 : ℝ) : ℂ) := by
    unfold d8I8Rate
    push_cast
    have H := congrArg (fun r : ℝ => (r : ℂ)) (Real.sq_sqrt ht.le)
    push_cast at H
    linear_combination 4 * (z : ℂ) ^ 2 * H -
      4 * (Real.sqrt t : ℂ) ^ 2 * (z : ℂ) ^ 2 * I_sq
  calc
    _ = (d8I8Rate (t, z) + d8I8Rate (t, -z)) /
        (d8I8Rate (t, z) * d8I8Rate (t, -z)) := by field_simp; ring
    _ = _ := by
      rw [he, hmul, mul_comm (↑t : ℂ), mul_div_mul_right _ _ (ofReal_ne_zero.mpr ht.ne')]

private theorem i8Sym_integrable {ε : ℂ} (hε : ε.re < 1 / 2) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun z : ℝ => i8Wt ε z * (d8I8Rate (t, z))⁻¹) (Ioo (-1) 1) := by
  refine (integrable_const t⁻¹).mono' (by unfold i8Wt d8I8Rate; fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_)
  rw [norm_mul, norm_inv]
  have hw : ‖i8Wt ε z‖ ≤ 1 := by
    unfold i8Wt
    have H := sq_lt_sq.mpr (show |z| < |(1 : ℝ)| by simpa using abs_lt.mpr hz)
    have hpos : 0 < 1 - z ^ 2 := by linarith
    rw [norm_cpow_eq_rpow_re_of_pos hpos]
    refine Real.rpow_le_one hpos.le (by nlinarith) ?_
    norm_num [sub_re, div_ofNat_re]
    linarith
  exact (mul_le_mul hw (inv_anti₀ ht (i8Rate_norm_ge t z)) (inv_nonneg.mpr (norm_nonneg _))
    zero_le_one).trans_eq (one_mul _)

/-- The full angular integral equals the symmetrized average before its normalization. -/
theorem d8_i8_angular_eq {ε : ℂ} (hε : ‖ε‖ < 1 / 2) {t : ℝ} (ht : 0 < t) :
    (∫ z in Ioo (-1 : ℝ) 1, i8Wt ε z * (d8I8Rate (t, z))⁻¹) =
      Gamma (1 / 2) * Gamma (3 / 2 - ε) / Gamma (2 - ε) * i8Ang ε t := by
  have hr : ε.re < 1 / 2 := (re_le_norm ε).trans_lt hε
  let f (z : ℝ) := i8Wt ε z * (d8I8Rate (t, z))⁻¹
  let g (z : ℝ) := i8Wt ε z / ((t + 4 * z ^ 2 : ℝ) : ℂ)
  have hf : IntegrableOn f (Ioo (-1) 1) := i8Sym_integrable hr ht
  have hF : IntervalIntegrable f volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hf
  have hn : IntervalIntegrable (fun z => f (-z)) volume (-1) 1 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := f) (a := (-1 : ℝ)) (b := 1)).mp hF
    simpa using h.symm
  have hN := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1 hn
  have hrF : (∫ z in Ioo (-1 : ℝ) 1, f (-z)) = ∫ z in Ioo (-1 : ℝ) 1, f z := by
    simp only [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num :
      (-1 : ℝ) ≤ 1)]
    simp [intervalIntegral.integral_comp_neg]
  have hsum : ∀ z ∈ Ioo (-1 : ℝ) 1, f z + f (-z) = 2 * g z := by
    intro z _
    unfold f g
    have he : i8Wt ε (-z) = i8Wt ε z := by simp [i8Wt]
    rw [he, ← mul_add, i8_inverse_reflect ht]
    ring
  have H := integral_add hf hN
  rw [hrF, setIntegral_congr_fun measurableSet_Ioo hsum, integral_const_mul, ← two_mul] at H
  have he : (∫ z in Ioo (-1 : ℝ) 1, f z) = ∫ z in Ioo (-1 : ℝ) 1, g z :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) H.symm
  have hg : Continuous g := by
    unfold g
    apply Continuous.div ?_ ?_ (fun _ => ofReal_ne_zero.mpr (i8_den_pos ht _).ne')
    · unfold i8Wt
      exact continuous_iff_continuousAt.mpr fun z =>
        (continuousAt_ofReal_cpow_const _ _ (Or.inl (by norm_num [sub_re, div_ofNat_re]; linarith)))
          |>.comp (by fun_prop : Continuous fun z : ℝ => 1 - z ^ 2).continuousAt
    · fun_prop
  have hev (z : ℝ) : g (-z) = g z := by simp [g, i8Wt]
  have hsplit : (∫ z in Ioo (-1 : ℝ) 1, g z) = 2 * ∫ z in Ioo (0 : ℝ) 1, g z := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have e : ∫ z in (-1 : ℝ)..0, g z = ∫ z in (0 : ℝ)..1, g z := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) g
      simpa only [hev, neg_zero] using this.symm
    rw [e, ← two_mul]
  obtain ⟨_, _, h2, h3, h1⟩ := i8_Gamma_facts hε
  change (∫ z in Ioo (-1 : ℝ) 1, f z) = _
  rw [he, hsplit]
  unfold i8Ang
  change 2 * _ = _ * (_ * ∫ z in Ioo (0 : ℝ) 1, g z)
  generalize Gamma (3 / 2 - ε) = G at *
  field_simp

end QED.ThreeLoopD
