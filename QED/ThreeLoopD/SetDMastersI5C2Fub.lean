/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Ker

/-!
# Angular integration inside the triangle integral for master `I₅`

The Taylor coefficients of the product integrand admit integrable bounds from
the same circle estimates as the triangle integral. Fubini then permits angular
integration at fixed triangle parameters.
-/

public section

open MeasureTheory Set Complex Metric

namespace QED.ThreeLoopD

/-- Product of the angular and triangle Taylor coefficients, including the photon denominator. -/
@[expose] noncomputable def i5C2TriangleAngular (t : ℝ) (p : ℝ × (ℝ × ℝ)) (k : ℕ) : ℂ :=
  (i5W t p.1)⁻¹ * i13Cauchy (i5WtC p.1) (i5TriFC t (i5W t p.1) p.2) k

private theorem i5C2_norm_TriFC {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w.re = t)
    {q : ℝ × ℝ} (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (k : ℕ) :
    ‖i5TriFC t w q k‖ ≤ 16 ^ k * (Real.exp (Real.pi / 8) * i5TriDom t q) := by
  rw [← i5Dsl_TriF ht hw hq k]
  have h := norm_i13Dsl_le (R := 1 / 4) (ρ := 1 / 8) (by norm_num) (by norm_num)
    (differentiableOn_i5TriF ht hw hq _)
    (fun ε hε => norm_i5TriF_le_dom (by rw [hε]; norm_num) ht hw hq) k 0 (by simp)
  refine h.trans_eq ?_
  rw [div_eq_mul_inv, ← inv_pow, mul_right_comm, ← mul_pow]
  norm_num

private theorem i5C2_integrableOn_TriFC {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w.re = t) (k : ℕ) :
    IntegrableOn (fun q => i5TriFC t w q k) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
  refine Integrable.mono'
    (((integrableOn_i5TriDom ht).const_mul (Real.exp (Real.pi / 8))).const_mul
      (16 ^ k))
    (show Measurable fun q => i5TriFC t w q k by
      unfold i5TriFC i5TriL i5X
      fun_prop).aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    fun q hq => i5C2_norm_TriFC ht hw hq k

private theorem i5C2_norm_WtC {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) (k : ℕ) :
    ‖i5WtC z k‖ ≤ 16 ^ k := by
  have hJ : I13Jet (fun ε => ((1 - z ^ 2 : ℝ) : ℂ) ^ (1 / 2 - ε)) (i5WtC z) :=
    (((i13Jet_exp ((-Real.log (1 - z ^ 2) : ℝ) : ℂ)).const_mul
      ((√(1 - z ^ 2) : ℝ) : ℂ)).congr (funext fun ε => (i5Wt_eq_exp hz ε).symm))
  rw [← hJ.dsl_eq k]
  have h := norm_i13Dsl_le (R := 1 / 4) (ρ := 1 / 8) (by norm_num) (by norm_num)
    (show DifferentiableOn ℂ (fun ε : ℂ => ((1 - z ^ 2 : ℝ) : ℂ) ^ (1 / 2 - ε)) _ by
      intro ε _
      exact (DifferentiableAt.const_cpow (by fun_prop)
        (Or.inl (ofReal_ne_zero.mpr (i5_one_sub_sq_pos hz).ne'))).differentiableWithinAt)
    (fun ε hε => norm_i5Wt_le (by linarith [re_le_norm ε]) hz) k 0 (by simp)
  refine h.trans_eq ?_
  rw [mul_one, div_eq_mul_inv, ← inv_pow, ← mul_pow]
  norm_num

private theorem i5C2_norm_cauchy {t z : ℝ} (ht : 0 < t) (hz : z ∈ Ioo (-1 : ℝ) 1)
    {q : ℝ × ℝ} (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (k : ℕ) :
    ‖i13Cauchy (i5WtC z) (i5TriFC t (i5W t z) q) k‖ ≤
      (k + 1 : ℝ) * (16 ^ k * (Real.exp (Real.pi / 8) * i5TriDom t q)) := by
  unfold i13Cauchy
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1),
        16 ^ k * (Real.exp (Real.pi / 8) * i5TriDom t q) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have h := norm_mul_le_of_le (i5C2_norm_WtC hz j)
        (i5C2_norm_TriFC ht (re_i5W t z) hq (k - j))
      rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le hjk] at h
    _ = _ := by simp

theorem measurable_i5C2TriangleAngular (t : ℝ) (k : ℕ) :
    Measurable fun p => i5C2TriangleAngular t p k := by
  unfold i5C2TriangleAngular i5W i13Cauchy i5WtC i5TriFC i5TriL i5X
  fun_prop

private theorem i5C2_integrable_angular {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun p => i5C2TriangleAngular t p k) ((volume.restrict (Ioo (-1 : ℝ) 1)).prod
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))) := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod
    (((((integrableOn_i5TriDom ht).const_mul (Real.exp (Real.pi / 8))).const_mul
      (16 ^ k)).const_mul ((k : ℝ) + 1)).const_mul t⁻¹))
    (measurable_i5C2TriangleAngular t k).aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
    (measurableSet_Ioi.prod measurableSet_Ioi))] with p hp
  have hw : ‖(i5W t p.1)⁻¹‖ ≤ t⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ ht (le_norm_i5W t p.1)
  simpa only [i5C2TriangleAngular, one_mul] using
    norm_mul_le_of_le hw (i5C2_norm_cauchy ht hp.1 hp.2 k)

/-- The angular integrals of the joint coefficients are integrable over the triangle. -/
theorem integrableOn_i5C2TriangleAngular_inner {t : ℝ} (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun q => ∫ z in Ioo (-1 : ℝ) 1, i5C2TriangleAngular t (z, q) k)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
  (i5C2_integrable_angular ht k).integral_prod_right

private theorem i5C2_integral_triangle {t : ℝ} (ht : 0 < t) (z : ℝ) (k : ℕ) :
    i5KerFC t z k =
      ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), i5C2TriangleAngular t (z, q) k := by
  unfold i5KerFC i5C2TriangleAngular i13Cauchy
  simp only [i5TriC, integral_const_mul]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro j _
    exact (i5C2_integrableOn_TriFC ht (re_i5W t z) (k - j)).const_mul _

/-- The angular integration may be performed at fixed triangle parameters. -/
theorem i5KerIC_eq_integral_i5C2TriangleAngular {t : ℝ} (ht : 0 < t) (k : ℕ) :
    i5KerIC t k = ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ∫ z in Ioo (-1 : ℝ) 1, i5C2TriangleAngular t (z, q) k := by
  unfold i5KerIC
  simp_rw [i5C2_integral_triangle ht]
  exact integral_integral_swap (f := fun z q => i5C2TriangleAngular t (z, q) k)
    (i5C2_integrable_angular ht k)

end QED.ThreeLoopD
