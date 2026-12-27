/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussRep
public import QED.DimReg.InsSmooth
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The integral over the parameter of one line

Let the variable `b` belong to a line, and let `U` be positive at `y`, where `y b = 0`. Along the
ray `y + t e_b`, `t ≥ 0`, the determinant `U` is at least `κ (1 + t)`.

* `rep_decay`: the terms of the iterated derivatives are at most
  `C (1 + t) ^ (-d / 2 - J) exp (-m b t)`, where `J` is the number of derivatives in the variable
  `b` if the constant `m b` is `0`, and `J = 0` otherwise;
* `integral_insPow_ray`: the integral over the ray of one more derivative in the variable `b` is
  the value at `y`. It converges also for a line without mass.
-/

@[expose] public section

open Matrix Set MvPolynomial MeasureTheory Filter Topology QED.DimReg.F3cJet

namespace QED.DimReg

/-- The growth of a polynomial along a ray. -/
theorem DegLe.bound {K : ℕ} {b : Fin K} {J a : ℕ} {q : MvPolynomial (Fin K) ℝ} (h : DegLe b J a q)
    (y : Fin K → ℝ) : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |eval (Function.update y b t) q| ≤ C * (1 + t) ^ ((a : ℝ) - J) := by
  classical
  refine ⟨∑ α ∈ q.support, |q.coeff α| * ∏ h ∈ Finset.univ.erase b, |y h| ^ α h,
    Finset.sum_nonneg fun α _ => mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun h _ => pow_nonneg (abs_nonneg _) _), fun t ht => ?_⟩
  rw [eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => ?_)
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b), Function.update_self, abs_mul,
    Finset.abs_prod]
  refine mul_le_mul (le_of_eq (Finset.prod_congr rfl fun h hh => ?_)) ?_ (abs_nonneg _)
    (Finset.prod_nonneg fun h _ => pow_nonneg (abs_nonneg _) _)
  · rw [Function.update_of_ne (Finset.ne_of_mem_erase hh), abs_pow]
  · have h1 : (α b : ℝ) ≤ a - J := by
      have := h α hα
      rw [le_sub_iff_add_le]
      exact_mod_cast this
    rw [abs_of_nonneg (pow_nonneg ht _), ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow ht (by linarith) (Nat.cast_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) h1)

namespace GaussForm

variable {L K : ℕ} {E : GaussForm L K} {d s : ℝ} {b : Fin K} {y : Fin K → ℝ}

/-- **The decay along the parameter of a line.** -/
theorem rep_decay {u : Fin (L + 1) → ℝ} (hu : E.B b = vecMulVec u u) (hy : y b = 0) {κ : ℝ}
    (hκ : 0 < κ) (hU : ∀ t : ℝ, 0 ≤ t → κ * (1 + t) ≤ eval (Function.update y b t) E.polyU)
    (hd : 0 < d) {J : ℕ} {l : List (MvPolynomial (Fin K) ℝ × ℕ)}
    (hl : ∀ t ∈ l, DegLe b J t.2 t.1) : ∃ C, ∀ t : ℝ, 0 ≤ t →
      |E.rep d s l (Function.update y b t)| ≤
        C * (1 + t) ^ (-(d / 2) - J) * Real.exp (-(E.m b * t)) := by
  obtain ⟨Cv, hCv, hV⟩ := (E.degLe_polyUV hu).2.bound y
  have h1 : ∀ t : ℝ, 0 ≤ t → E.expo s (Function.update y b t) ≤
      Real.exp (-(∑ h, y h * E.m h) + |s| * (Cv / κ)) * Real.exp (-(E.m b * t)) := by
    intro t ht
    have ht' : 0 < 1 + t := by linarith
    have hUt := (mul_pos hκ ht').trans_le (hU t ht)
    have h2 : ∑ h, Function.update y b t h * E.m h = ∑ h, y h * E.m h + E.m b * t := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b),
        ← Finset.sum_erase_add _ (fun h => y h * E.m h) (Finset.mem_univ b),
        Function.update_self, hy, Finset.sum_congr rfl fun h hh => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)]]
      ring
    have h3 : |eval (Function.update y b t) E.polyV / eval (Function.update y b t) E.polyU| ≤
        Cv / κ := by
      rw [abs_div, abs_of_pos hUt, div_le_div_iff₀ hUt hκ]
      have h4 := hV t ht
      simp only [Nat.cast_one, Nat.cast_zero, sub_zero, Real.rpow_one] at h4
      calc _ ≤ Cv * (1 + t) * κ := mul_le_mul_of_nonneg_right h4 hκ.le
        _ = Cv * (κ * (1 + t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hU t ht) hCv
    have h5 := (neg_abs_le _).trans' (neg_le_neg
      ((abs_mul s _).le.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg s))))
    rw [expo, h2, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith
  have h2 : ∃ C, ∀ t : ℝ, 0 ≤ t → |(l.map fun p => eval (Function.update y b t) p.1 *
      eval (Function.update y b t) E.polyU ^ (-(d / 2) - p.2)).sum| ≤
        C * (1 + t) ^ (-(d / 2) - J) := by
    clear h1
    induction l with
    | nil => exact ⟨0, fun t _ => by simp⟩
    | cons p l ih =>
      obtain ⟨C, hC⟩ := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
      obtain ⟨Cq, hCq, hq⟩ := (hl p List.mem_cons_self).bound y
      refine ⟨Cq * κ ^ (-(d / 2) - p.2) + C, fun t ht => ?_⟩
      have ht' : 0 < 1 + t := by linarith
      have hUt := (mul_pos hκ ht').trans_le (hU t ht)
      have hp : -(d / 2) - (p.2 : ℝ) ≤ 0 := by
        have := (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)
        linarith
      have h3 : eval (Function.update y b t) E.polyU ^ (-(d / 2) - p.2) ≤
          κ ^ (-(d / 2) - p.2) * (1 + t) ^ (-(d / 2) - p.2) := by
        rw [← Real.mul_rpow hκ.le ht'.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hκ ht') (hU t ht) hp
      rw [List.map_cons, List.sum_cons, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hC t ht))
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hUt _)]
      refine (mul_le_mul (hq t ht) h3 (Real.rpow_nonneg hUt.le _)
        (mul_nonneg hCq (Real.rpow_nonneg ht'.le _))).trans (le_of_eq ?_)
      rw [show -(d / 2) - (J : ℝ) = (p.2 - J : ℝ) + (-(d / 2) - p.2) by ring, Real.rpow_add ht']
      ring
  obtain ⟨C, hC⟩ := h2
  refine ⟨C * Real.exp (-(∑ h, y h * E.m h) + |s| * (Cv / κ)), fun t ht => ?_⟩
  rw [rep, abs_mul, abs_of_pos (show 0 < E.expo s _ from Real.exp_pos _)]
  refine (mul_le_mul (hC t ht) (h1 t ht) (Real.exp_pos _).le
    ((abs_nonneg _).trans (hC t ht))).trans (le_of_eq ?_)
  ring

/-- **The integral over the parameter of a line.** One more derivative in the variable `b` of the
line, integrated over the ray, gives the value at the start of the ray. -/
theorem integral_insPow_ray (hE : ∀ h, (E.B h).IsSymm) {u : Fin (L + 1) → ℝ}
    (hu : E.B b = vecMulVec u u) (hm : 0 ≤ E.m b) (hy : y b = 0) {κ : ℝ} (hκ : 0 < κ)
    (hU : ∀ t : ℝ, 0 ≤ t → κ * (1 + t) ≤ eval (Function.update y b t) E.polyU) (hd : 0 < d)
    (hs : Smooth {y | 0 < eval y E.polyU} fun y => (E.gauss d s y : ℂ)) (k : Fin K → ℕ) :
    IntegrableOn (fun t => insPow (k + Pi.single b 1) (fun y => (E.gauss d s y : ℂ))
        (Function.update y b t)) (Ioi 0) ∧
      ∫ t in Ioi 0, insPow (k + Pi.single b 1) (fun y => (E.gauss d s y : ℂ))
        (Function.update y b t) = insPow k (fun y => (E.gauss d s y : ℂ)) y := by
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < eval (Function.update y b t) E.polyU := fun t ht =>
    (mul_pos hκ (by linarith)).trans_le (hU t ht)
  have key (k : Fin K → ℕ) : ∃ C, ∀ t : ℝ, 0 ≤ t →
      ‖insPow k (fun y => (E.gauss d s y : ℂ)) (Function.update y b t)‖ ≤
        C * (1 + t) ^ (-(d / 2) - (if E.m b = 0 then k b else 0 : ℕ)) *
          Real.exp (-(E.m b * t)) := by
    classical
    obtain ⟨l, h1, h2⟩ := E.exists_rep d s hE k
    obtain ⟨C, hC⟩ := rep_decay (s := s) hu hy hκ hU hd (fun t ht => h2 b ⟨u, hu⟩ t ht)
    exact ⟨C, fun t ht => by rw [h1 _ (hpos t ht), Complex.norm_real]; convert hC t ht⟩
  have hder : ∀ t ∈ Ici (0 : ℝ), HasDerivAt
      (fun t => insPow k (fun y => (E.gauss d s y : ℂ)) (Function.update y b t))
      (-insPow (k + Pi.single b 1) (fun y => (E.gauss d s y : ℂ)) (Function.update y b t)) t := by
    intro t ht
    have h1 := hasDerivAt_comp_update
      ((hs.insPow k).differentiableAt (hpos t ht)).hasFDerivAt b
    simp only [Function.update_idem, Function.update_self] at h1
    refine h1.congr_deriv ?_
    rw [← hs.ins_insPow k b (hpos t ht), (hs.insPow k).ins_eq b (hpos t ht), neg_neg]
  have hmeas : AEStronglyMeasurable (fun t => insPow (k + Pi.single b 1)
      (fun y => (E.gauss d s y : ℂ)) (Function.update y b t)) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have h1 := ((hs.insPow (k + Pi.single b 1)).differentiableAt
      (hpos t (le_of_lt ht))).continuousAt
    have h2 : Continuous (Function.update y b) := continuous_const.update b continuous_id
    exact (ContinuousAt.comp (f := Function.update y b) h1 h2.continuousAt).continuousWithinAt
  have hint : IntegrableOn (fun t => insPow (k + Pi.single b 1)
      (fun y => (E.gauss d s y : ℂ)) (Function.update y b t)) (Ioi 0) := by
    obtain ⟨C, hC⟩ := key (k + Pi.single b 1)
    by_cases h0 : E.m b = 0
    · have h1 : IntegrableOn (fun t : ℝ => (t + 1) ^ (-(d / 2) - ((k b + 1 : ℕ) : ℝ))) (Ioi 0) :=
        integrableOn_add_rpow_Ioi_of_lt (by push_cast; have := (k b).cast_nonneg (α := ℝ); linarith)
          (by norm_num)
      refine (h1.const_mul C).mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have := hC t (le_of_lt ht)
      simpa [h0, add_comm t 1] using this
    · have hm' : 0 < E.m b := lt_of_le_of_ne hm (Ne.symm h0)
      refine ((exp_neg_integrableOn_Ioi 0 hm').const_mul |C|).mono' hmeas
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      have ht0 : (0 : ℝ) < t := ht
      refine (hC t ht0.le).trans ?_
      rw [neg_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h2 : (1 + t) ^ (-(d / 2) - ((if E.m b = 0 then (k + Pi.single b 1 : Fin K → ℕ) b
          else 0 : ℕ) : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by
            have := (Nat.cast_nonneg (if E.m b = 0 then (k + Pi.single b 1 : Fin K → ℕ) b
              else 0) : (0 : ℝ) ≤ _)
            linarith)
      calc _ ≤ |C| * (1 + t) ^ (-(d / 2) - ((if E.m b = 0 then (k + Pi.single b 1 : Fin K → ℕ) b
            else 0 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self C)
              (Real.rpow_nonneg (by linarith) _)
        _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) h2
  have hlim : Tendsto (fun t => insPow k (fun y => (E.gauss d s y : ℂ)) (Function.update y b t))
      atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := key k
    have h1 : Tendsto (fun t : ℝ => |C| * (t + 1) ^ (-(d / 2))) atTop (𝓝 (|C| * 0)) :=
      ((tendsto_rpow_neg_atTop (half_pos hd)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_id)).const_mul _
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => ?_) h1
    refine (hC t ht).trans ?_
    have h2 : (1 + t) ^ (-(d / 2) - ((if E.m b = 0 then k b else 0 : ℕ) : ℝ)) ≤
        (1 + t) ^ (-(d / 2)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have := (Nat.cast_nonneg (if E.m b = 0 then k b else 0) : (0 : ℝ) ≤ _)
          linarith)
    have h3 : Real.exp (-(E.m b * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hm ht; linarith)
    have h4 : (0 : ℝ) ≤ (1 + t) ^ (-(d / 2) - ((if E.m b = 0 then k b else 0 : ℕ) : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    rw [add_comm t 1]
    calc _ ≤ |C| * (1 + t) ^ (-(d / 2) - ((if E.m b = 0 then k b else 0 : ℕ) : ℝ)) *
          Real.exp (-(E.m b * t)) := by gcongr; exact le_abs_self C
      _ ≤ |C| * (1 + t) ^ (-(d / 2) - ((if E.m b = 0 then k b else 0 : ℕ) : ℝ)) * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  refine ⟨hint, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hder hint.neg hlim
  rw [integral_neg, zero_sub, neg_inj] at h
  rw [h, ← hy, Function.update_eq_self]

end GaussForm

end QED.DimReg
