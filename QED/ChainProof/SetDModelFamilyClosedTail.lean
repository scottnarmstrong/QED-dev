/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilyGaussianDeriv
public import QED.ChainProof.SetDModelFamilyDomain
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Removing a closed insertion by a Schwinger tail

On the fixed Wick contour the closed denominators are real and at least
one. One-dimensional Laplace integration at fixed loop coordinates
therefore removes the inserted denominator by an absolutely convergent
tail integral.
-/

public section

open Complex Matrix MeasureTheory Set Filter MvPolynomial
open QED.ThreeLoopD.SetDTrace (sdTraceDen)
open QED.Algebra.DiracTrace (dotV)

namespace QED.ChainProof.SetDModel

private noncomputable def flatWickArg (x : Fin 3 × Fin 4 → ℝ) : Fin 3 × Fin 4 → ℂ :=
  sdModelWickLinear (fun j => (x j : ℂ))

private theorem continuous_eval_wick (P : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    Continuous (fun x => eval (flatWickArg x) P) := by
  have hc (j : Fin 3 × Fin 4) : Continuous (fun x => flatWickArg x j) := by
    by_cases hj : j.2 = 0 <;>
      simp only [flatWickArg, sdModelWickLinear, hj, ite_true, ite_false]
    all_goals fun_prop
  simp only [eval_eq]
  fun_prop

private theorem dotV_wick_row (x : Fin 3 × Fin 4 → ℝ) (r : Fin 3 → ℤ) :
    let v := fun μ => ∑ s, (r s : ℂ) * flatWickArg x (s, μ)
    dotV v v = (∑ μ : Fin 4, (∑ s, (r s : ℝ) * x (s, μ)) ^ 2 : ℝ) := by
  intro v
  have hv (μ : Fin 4) :
      v μ = (if μ = 0 then I else 1) * (∑ s, (r s : ℝ) * x (s, μ) : ℝ) := by
    simp only [v, flatWickArg, sdModelWickLinear, ofReal_sum, ofReal_mul, ofReal_intCast]
    by_cases h : μ = 0
    · simp only [h, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    · simp [h]
  simp only [dotV, QED.Minkowski.metric, Fin.sum_univ_four, hv, ofReal_sum]
  norm_num [ofReal_pow]
  ring_nf
  simp [I_sq]

/-- At fixed Wick momenta every closed denominator takes a positive real value. -/
theorem sdModel_closedDen_wick {i : Fin 9} (hi : i = 5 ∨ i = 6 ∨ i = 7)
    (x : Fin 3 × Fin 4 → ℝ) :
    eval (sdModelWickLinear (fun j => (x j : ℂ))) (sdModelFamilyDenPolynomial i) =
      ((∑ μ : Fin 4, (∑ s, (sdModelFamilyRows i s : ℝ) * x (s, μ)) ^ 2) + 1 : ℝ) := by
  have h := sdModel_eval_familyDenPolynomial i (flatWickArg x)
  change eval (flatWickArg x) (sdModelFamilyDenPolynomial i) = _
  rw [h, ofReal_add, ofReal_one]
  rw [← dotV_wick_row x (sdModelFamilyRows i)]
  let v (k : Fin 3) : Fin 4 → ℂ := fun μ => flatWickArg x (k, μ)
  rcases hi with rfl | rfl | rfl
  · change dotV (v 2) (v 2) + 1 = _
    congr 2
    all_goals funext μ; simp [v, sdModelFamilyRows, Fin.sum_univ_three]
  · change dotV (v 2 + v 0) (v 2 + v 0) + 1 = _
    congr 2
    all_goals funext μ; simp [v, sdModelFamilyRows, Fin.sum_univ_three, add_comm]
  · change dotV (v 2 + v 0 + v 1) (v 2 + v 0 + v 1) + 1 = _
    congr 2
    all_goals
      funext μ
      simp [v, sdModelFamilyRows, Fin.sum_univ_three]
      ring

private theorem exponent_update_sub (z : Fin 9 → ℝ) (i : Fin 9)
    (t : ℝ) (x : Fin 3 × Fin 4 → ℝ) :
    sdModelFamilyExponent (Function.update z i t) x =
      sdModelFamilyExponent z x +
        ((t - z i : ℝ) : ℂ) * eval (flatWickArg x) (sdModelFamilyDenPolynomial i) := by
  simp only [sdModelFamilyExponent, flatWickArg]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self,
    ← Finset.sum_erase_add (f := fun j => (z j : ℂ) * _) _ (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, ((Function.update z i t j : ℝ) : ℂ) *
      eval (sdModelWickLinear (fun k => (x k : ℂ))) (sdModelFamilyDenPolynomial j)) =
      ∑ j ∈ Finset.univ.erase i, (z j : ℂ) *
        eval (sdModelWickLinear (fun k => (x k : ℂ))) (sdModelFamilyDenPolynomial j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, ofReal_sub]
  ring

private theorem exp_tail (d a : ℝ) (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => d * Real.exp (-(d * (t - a)))) (Ioi a) ∧
      (∫ t in Ioi a, d * Real.exp (-(d * (t - a)))) = 1 := by
  have he (t : ℝ) : -(d * (t - a)) = d * a + (-d) * t := by ring
  simp only [he, Real.exp_add, ← mul_assoc]
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) a
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hd), neg_div_neg_eq,
    neg_mul, Real.exp_neg]
  field_simp [hd.ne']

/-- For a closed line, the moment with one extra insertion integrates over
its parameter tail to the original moment. -/
theorem sdModel_familyGaussianMoment_eq_Ioi_closed (z : Fin 9 → ℝ)
    (hz : z ∈ sdModelFamilyGaussianDomain)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (i : Fin 9)
    (hi : i = 5 ∨ i = 6 ∨ i = 7) :
    IntegrableOn
        (fun t => sdModelFamilyGaussianMoment (P * sdModelFamilyDenPolynomial i)
          (Function.update z i t)) (Ioi (z i)) ∧
      sdModelFamilyGaussianMoment P z =
        ∫ t in Ioi (z i), sdModelFamilyGaussianMoment (P * sdModelFamilyDenPolynomial i)
          (Function.update z i t) := by
  let a := z i
  let d (x : Fin 3 × Fin 4 → ℝ) :=
    (∑ μ : Fin 4, (∑ s, (sdModelFamilyRows i s : ℝ) * x (s, μ)) ^ 2) + 1
  let f (x : Fin 3 × Fin 4 → ℝ) := eval (flatWickArg x) P * exp (-sdModelFamilyExponent z x)
  let μ : Measure ℝ := volume.restrict (Ioi a)
  let F (q : ℝ × (Fin 3 × Fin 4 → ℝ)) :=
    f q.2 * (d q.2 * Real.exp (-(d q.2 * (q.1 - a))) : ℝ)
  have hc (j : Fin 9) := continuous_eval_wick (sdModelFamilyDenPolynomial j)
  have hQ : Continuous (sdModelFamilyExponent z) :=
    continuous_finsetSum _ fun j _ => (hc j).const_mul _
  have hf : Continuous f := (continuous_eval_wick P).mul (continuous_exp.comp hQ.neg)
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hm : Continuous F := by
    unfold F
    fun_prop (disch := assumption)
  have hpos (x : Fin 3 × Fin 4 → ℝ) : 0 < d x :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_lt_one
  obtain ⟨hsum, hA⟩ := sdModel_familyGaussianDomain_pos hz
  have hfi : Integrable f := sdModel_integrable_familyGaussian z hsum.ne' hA P
  have hslice (x : Fin 3 × Fin 4 → ℝ) : Integrable (fun t => F (t, x)) μ := by
    exact (exp_tail (d x) a (hpos x)).1.ofReal.const_mul (f x)
  have hnorm (x : Fin 3 × Fin 4 → ℝ) : (∫ t, ‖F (t, x)‖ ∂μ) = ‖f x‖ := by
    simp only [F, norm_mul, norm_real, Real.norm_of_nonneg
      (mul_nonneg (hpos x).le (Real.exp_pos _).le)]
    rw [integral_const_mul, (exp_tail (d x) a (hpos x)).2, mul_one]
  have hI : Integrable F (μ.prod volume) :=
    (integrable_prod_iff' hm.measurable.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hslice, hfi.norm.congr (Eventually.of_forall fun x => (hnorm x).symm)⟩
  have hslice' (x : Fin 3 × Fin 4 → ℝ) : (∫ t, F (t, x) ∂μ) = f x := by
    simp only [F]
    rw [integral_const_mul, integral_complex_ofReal, (exp_tail (d x) a (hpos x)).2,
      ofReal_one, mul_one]
  have hr (t : ℝ) : sdModelFamilyGaussianMoment (P * sdModelFamilyDenPolynomial i)
      (Function.update z i t) = ∫ x, F (t, x) := by
    unfold sdModelFamilyGaussianMoment
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [exponent_update_sub, map_mul]
    change eval (flatWickArg x) P * eval (flatWickArg x) (sdModelFamilyDenPolynomial i) *
      exp (-(sdModelFamilyExponent z x +
        ((t - a : ℝ) : ℂ) * eval (flatWickArg x) (sdModelFamilyDenPolynomial i))) = _
    have hden : eval (flatWickArg x) (sdModelFamilyDenPolynomial i) = (d x : ℂ) :=
      sdModel_closedDen_wick hi x
    rw [hden]
    change eval (flatWickArg x) P * (d x : ℂ) *
      exp (-(sdModelFamilyExponent z x + ((t - a : ℝ) : ℂ) * (d x : ℂ))) =
      f x * (d x * Real.exp (-(d x * (t - a))) : ℝ)
    rw [mul_comm ((t - a : ℝ) : ℂ), neg_add, exp_add]
    simp only [f, ofReal_mul, ofReal_exp, ofReal_neg]
    ring
  refine ⟨hI.integral_prod_left.congr (Eventually.of_forall fun t => (hr t).symm), ?_⟩
  simp_rw [hr]
  rw [← integral_prod F hI, integral_prod_symm F hI]
  simp only [hslice', sdModelFamilyGaussianMoment, f, flatWickArg]

end QED.ChainProof.SetDModel
