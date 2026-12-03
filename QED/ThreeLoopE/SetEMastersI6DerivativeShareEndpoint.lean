/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeShareIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Both endpoint limits of the share primitive

Integrability gives a finite lower limit. Words with a nonzero letter
vanish at that endpoint. The remaining logarithmic polynomial has
zero constant term, so the finite lower limit is zero.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog.HPL

namespace QED.ThreeLoopE

private theorem i6_primitive_left_exists {F f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioo (0 : ℝ) 1))
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt f t)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f t) t) :
    ∃ c : ℝ, Tendsto F (𝓝[>] 0) (𝓝 c) := by
  let G (t : ℝ) := ∫ x in (0 : ℝ)..t, f x
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  have hdG (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (f t) t := by
    have H := hI.mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2.le)
    exact intervalIntegral.integral_hasDerivAt_right H
      ((show ContinuousOn f (Ioo (0 : ℝ) 1) from
        fun x hx => (hf x hx).continuousWithinAt).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hf t ht)
  let t₀ : ℝ := 1 / 2
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num [t₀]
  let c := F t₀ - G t₀
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : F t - G t = c := by
    have H (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (fun x => F x - G x) 0 x := by
      simpa only [sub_self] using (hd x hx).fun_sub (hdG x hx)
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (H x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (H x hx).deriv) ht ht₀
  have hc : ContinuousOn G (Icc 0 1) := by
    have H := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hI
    rw [← uIcc_of_le zero_le_one] at H ⊢
    exact intervalIntegral.continuousOn_primitive_interval H
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := by
    apply (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
    exact mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
  refine ⟨G 0 + c, (hG.add_const c).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  linear_combination -(he x hx)

private theorem i6_wordSum_lower_zero (W : I6WordCombination)
    (hW : ∀ p ∈ W, p.2 ≠ []) {l : ℝ}
    (hl : Tendsto (fun s => i6MovingWordSum 1 s W) (𝓝[>] 0) (𝓝 l)) : l = 0 := by
  classical
  have hpoly (Z : I6WordCombination) (hZ : ∀ p ∈ Z, p.2 ≠ []) :
      ∃ P : Polynomial ℝ, P.eval 0 = 0 ∧
        Tendsto (fun s => i6MovingWordSum 1 s Z - P.eval (log s)) (𝓝[>] 0) (𝓝 0) := by
    induction Z with
    | nil =>
      refine ⟨0, by simp, ?_⟩
      simp [i6MovingWordSum]
    | cons p Z ih =>
      obtain ⟨c,w⟩ := p
      obtain ⟨P, hP, hlim⟩ := ih (fun q hq => hZ q (List.mem_cons_of_mem _ hq))
      by_cases hw : AllZero (w.map I6MovingLetter.fixed)
      · let Q := Polynomial.monomial w.length (c / w.length.factorial)
        have hne : w.length ≠ 0 := fun e => hZ _ List.mem_cons_self (List.length_eq_zero_iff.mp e)
        refine ⟨Q + P, by simp [Q, Polynomial.eval_monomial, zero_pow hne, hP], ?_⟩
        have hh (s : ℝ) : i6MovingHPL 1 w s = (log s) ^ w.length / w.length.factorial := by
          cases w with
          | nil => simp [i6MovingHPL]
          | cons a w => rw [i6MovingHPL, ite_eq_left hw, List.length_cons]
        convert hlim using 1
        funext s
        simp only [i6MovingWordSum, Polynomial.eval_add, Q, Polynomial.eval_monomial, hh]
        ring
      · refine ⟨P, hP, ?_⟩
        have h := (i6_movingHPL_tendsto_argument_zero ⟨one_pos,le_rfl⟩ w hw).const_mul c
        convert h.add hlim using 1
        · funext s
          simp only [i6MovingWordSum]
          ring
        · ring
  obtain ⟨P, hP, h⟩ := hpoly W hW
  have he : Tendsto (fun s => P.eval (log s)) (𝓝[>] 0) (𝓝 l) := by
    convert hl.sub h using 1
    · funext s
      simp
    · simp
  exact (i6_polynomial_finite_limit_bot tendsto_log_nhdsGT_zero he).symm.trans hP

/-- An absolutely integrable fixed-word density is evaluated by the share endpoint. -/
theorem i6_shareIntegral_endpoint (P : I6PeriodExpr) (hp : ∀ p ∈ P, p.sharePower ≤ 1)
    (hi : IntegrableOn (i6ShareIntegrand P) (Ioo (0 : ℝ) 1)) :
    (∫ s in Ioo (0 : ℝ) 1, i6ShareIntegrand P s) =
      i6WordCombinationReg 1 (i6ShareWords (i6SharePrimitive P)) := by
  let W := i6ShareWords (i6SharePrimitive P)
  have he : ∀ p ∈ W, p.2 ≠ [] := by
    intro p hp
    unfold W i6ShareWords i6SharePrimitive at hp
    simp only [List.map_map, List.mem_map, Function.comp_def] at hp
    obtain ⟨q, _, rfl⟩ := hp
    simp
  have hd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s => i6MovingWordSum 1 s W) (i6ShareIntegrand P s) s :=
    i6_sharePrimitive_deriv P hp hs
  have hf (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) := i6_shareIntegrand_continuous P hs
  obtain ⟨c, hc⟩ := i6_primitive_left_exists hi hf hd
  rw [i6_wordSum_lower_zero W he hc] at hc
  exact i6_moving_wordSum_limit_eq_reg ⟨one_pos,le_rfl⟩ W (i6_primitive_endpoint hi hf hd hc)

end QED.ThreeLoopE
