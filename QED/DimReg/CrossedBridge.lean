/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.CrossedBridgePointwise
import QED.DimReg.CrossedBridgeNumerator1
import QED.DimReg.CrossedBridgeNumerator2
import QED.DimReg.CrossedBridgePower
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.Ring

/-!
# Domination and convergence of the crossed-ladder simplex integral

The two trace numerators are expanded in group monomials with polynomial
dimension coefficients. The monomial certificates bound the central quotients,
and `QED/DimReg/CrossedBridgePower.lean` controls the change of powers. The
resulting majorant has exponent (19/20) in each of the five coordinates.
-/

public section

open Complex Filter MeasureTheory Topology

namespace QED.DimReg.CrossedBridge

open QED.DimReg.TwoLoopBridgeX QED.TwoLoop.UnitXClose QED.TwoLoop.UnitXGraph
open QED.Integration.Feynman (simplexSet simplexPoint)

private theorem eventually_norm_gamma_le {k : ℂ} (hk : 4 < k.re) :
    ∀ᶠ d : ℂ in 𝓝 4, ‖Gamma (k - d)‖ ≤ ‖Gamma (k - 4)‖ + 1 := by
  have hc : ContinuousAt (fun d => Gamma (k - d)) 4 := by
    refine (continuousAt_Gamma (k - 4) fun n hn => ?_).comp (by fun_prop)
    have h := congrArg Complex.re hn
    simp only [sub_re, neg_re, natCast_re, show (4 : ℂ).re = 4 by norm_num] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  filter_upwards [hc.tendsto.eventually (eventually_norm_sub_lt (Gamma (k - 4)) zero_lt_one)]
    with d hd
  calc
    ‖Gamma (k - d)‖ ≤ ‖Gamma (k - d) - Gamma (k - 4)‖ + ‖Gamma (k - 4)‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith

private theorem norm_weighted_xNumerator_le {m : ℕ} {d ψ : ℂ} {A M c a b C K : ℝ}
    (hA : 0 < A) (hM : 0 < M) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    (hs : ∑ k, gz A M c a b k = 1) (hz1 : ∀ k, gz A M c a b k ≤ 1)
    (hd : ‖d - 4‖ ≤ 1 / 100) (hK : ‖Gamma (↑m + 4 - d)‖ ≤ K)
    (hψ : ‖M * ψ‖ / (gXU A M c a b ^ 4 * gXEn A M c a b ^ m) ≤
      C * mono (gz A M c a b) (fun _ => (-(9 / 10) : ℝ))) :
    ‖(M : ℂ) * (gXU A M c a b : ℂ) ^ (-(d / 2)) *
        (Gamma (↑m + 4 - d) / 2 * (gXE A M c a b : ℂ) ^ (d - (↑m + 4)) * ψ /
          (gXU A M c a b : ℂ) ^ (m + 2))‖ ≤
      (K / 2 * C) * mono (gz A M c a b) (fun _ => (-(19 / 20) : ℝ)) := by
  let z := gz A M c a b
  let U := (gXU A M c a b : ℂ)
  let E := (gXE A M c a b : ℂ)
  let G := Gamma (↑m + 4 - d)
  let w := U ^ (-(d / 2)) * E ^ (d - (↑m + 4)) / U ^ (m + 2)
  let D := gXU A M c a b ^ 4 * gXEn A M c a b ^ m
  have hz := gz_pos hA hM hc ha hb
  have hK0 := (norm_nonneg _).trans hK
  have hD : 0 < D := by
    have := gXU_pos hA hM hc ha hb
    have : 0 < gXEn A M c a b := by unfold gXEn; positivity
    dsimp [D]
    positivity
  have hw := norm_xDimensionWeight_le m hA hM hc ha hb hs hz1 hd
  have e : (M : ℂ) * U ^ (-(d / 2)) *
      (G / 2 * E ^ (d - (↑m + 4)) * ψ / U ^ (m + 2)) =
        G / 2 * (M * ψ) * w := by
    dsimp only [w]
    ring
  change ‖(M : ℂ) * U ^ (-(d / 2)) *
    (G / 2 * E ^ (d - (↑m + 4)) * ψ / U ^ (m + 2))‖ ≤ _
  rw [e, norm_mul, norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (K / 2 * ‖(M : ℂ) * ψ‖) * (mono z (fun _ => (-1 / 20 : ℝ)) / D) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK (by norm_num)) (norm_nonneg _))
        hw (norm_nonneg _) (by positivity)
    _ = K / 2 * (‖(M : ℂ) * ψ‖ / D) * mono z (fun _ => (-1 / 20 : ℝ)) := by ring
    _ ≤ K / 2 * (C * mono z (fun _ => (-(9 / 10) : ℝ))) * mono z (fun _ => (-1 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ (by positivity))
        (mono_pos hz _).le
    _ = _ := by
      have e : (fun _ : Fin 5 => (-(9 / 10) : ℝ)) + (fun _ => (-1 / 20 : ℝ)) =
          fun _ => (-(19 / 20) : ℝ) := by
        funext k
        norm_num [Pi.add_apply]
      rw [← mul_assoc (K / 2) C, mul_assoc (K / 2 * C), ← mono_add hz, e]

private theorem norm_xTermD_le {d : ℂ} {A M c a b : ℝ} (hA : 0 < A) (hM : 0 < M)
    (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hs : ∑ k, gz A M c a b k = 1)
    (hz1 : ∀ k, gz A M c a b k ≤ 1) (hd : ‖d - 4‖ ≤ 1 / 100)
    {K₁ K₂ : ℝ} (hK₁ : ‖Gamma (6 - d)‖ ≤ K₁) (hK₂ : ‖Gamma (5 - d)‖ ≤ K₂) :
    ‖xTermD d A M c a b‖ ≤
      (K₁ / 2 * (5 * absSum (xNumeratorTerms1.map dimensionTermBound)) +
        K₂ / 2 * (5 * absSum (xNumeratorTerms2.map dimensionTermBound))) *
        mono (gz A M c a b) (fun _ => (-(19 / 20) : ℝ)) := by
  have he : ‖((4 : ℂ) - d) / 2‖ ≤ 1 := by
    rw [norm_div, norm_sub_rev, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have h₁ := dimensionTerms_bound hA hM hc ha hb hz1 hs (by decide)
    xNumeratorTerms1_ok he
  have h₂ := dimensionTerms_bound hA hM hc ha hb hz1 hs (by decide)
    xNumeratorTerms2_ok he
  rw [eval_xNumeratorTerms1] at h₁
  rw [eval_xNumeratorTerms2] at h₂
  norm_num only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd] at h₁ h₂
  have hh₁ := norm_weighted_xNumerator_le (m := 2)
    (ψ := gPsi1d d A (M / 2) M c a b)
    (C := 5 * absSum (xNumeratorTerms1.map dimensionTermBound)) hA hM hc ha hb hs hz1 hd
    (by simpa only [Nat.cast_ofNat, show (2 + 4 : ℂ) = 6 by norm_num] using hK₁) h₁
  have hh₂ := norm_weighted_xNumerator_le (m := 1)
    (ψ := gPsi2d d A (M / 2) M c a b)
    (C := 5 * absSum (xNumeratorTerms2.map dimensionTermBound)) hA hM hc ha hb hs hz1 hd
    (by simpa only [Nat.cast_one, show (1 + 4 : ℂ) = 5 by norm_num] using hK₂) h₂
  unfold xTermD
  rw [mul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd, show (2 + 4 : ℂ) = 6 by norm_num,
    show (1 + 4 : ℂ) = 5 by norm_num] at hh₁ hh₂
  exact add_le_add hh₁ hh₂

/-- A single integrable majorant dominates the crossed-ladder integrand near dimension four. -/
theorem exists_dom_xTermS : ∃ δ > 0, ∃ g : (Fin 4 → ℝ) → ℝ, IntegrableOn g (simplexSet 4) ∧
    ∀ d : ℂ, ‖d - 4‖ < δ → ∀ᵐ y ∂(volume.restrict (simplexSet 4)), ‖xTermS d y‖ ≤ g y := by
  let K₁ := ‖Gamma (6 - 4)‖ + 1
  let K₂ := ‖Gamma (5 - 4)‖ + 1
  let C := K₁ / 2 * (5 * absSum (xNumeratorTerms1.map dimensionTermBound)) +
    K₂ / 2 * (5 * absSum (xNumeratorTerms2.map dimensionTermBound))
  have hγ := (eventually_norm_gamma_le (k := 6) (by norm_num)).and
    (eventually_norm_gamma_le (k := 5) (by norm_num))
  obtain ⟨ε, hε, hγ⟩ := Metric.mem_nhds_iff.mp hγ
  refine ⟨min ε (1 / 100), lt_min hε (by norm_num),
    fun y => C * ∏ k, simplexPoint y k ^ (-(19 / 20) : ℝ), ?_, ?_⟩
  · exact (QED.Integration.TwoLoop.integrableOn_prod_simplexPoint_rpow (m := 4)
      Finset.univ (s := 19 / 20) (by norm_num) (by norm_num)).const_mul C
  · intro d hd
    have hγd := hγ (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hd.trans_le (min_le_left _ _)))
    filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos (by norm_num : 0 < 4)]
      with y hy
    have hg : gz (simplexPoint y 0) (simplexPoint y 1) (simplexPoint y 2)
        (simplexPoint y 3) (simplexPoint y 4) = simplexPoint y := by
      funext i
      fin_cases i <;> rfl
    have h := norm_xTermD_le (hy 0) (hy 1) (hy 2) (hy 3) (hy 4)
      (by rw [hg]; exact sum_simplexPoint y)
      (by rw [hg]; exact simplexPoint_le_one hy)
      (hd.le.trans (min_le_right _ _)) hγd.1 hγd.2
    simpa only [hg, mono, xTermS, C, K₁, K₂] using h

/-- The dimensionally regularized simplex integral tends to the model's massless X integral. -/
theorem tendsto_integral_xTermS :
    Tendsto (fun d : ℂ => ∫ y in simplexSet 4, xTermS d y) (𝓝 4)
      (𝓝 ((∫ y in simplexSet 4, crossedZero (simplexPoint y) : ℝ) : ℂ)) := by
  obtain ⟨δ, hδ, g, hg, hbound⟩ := exists_dom_xTermS
  have hb : ∀ᶠ d : ℂ in 𝓝 4, ∀ᵐ y ∂(volume.restrict (simplexSet 4)), ‖xTermS d y‖ ≤ g y :=
    (eventually_norm_sub_lt (4 : ℂ) hδ).mono hbound
  simpa only [integral_complex_ofReal] using
    tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall aeStronglyMeasurable_xTermS) hb hg ae_tendsto_xTermS_four

end QED.DimReg.CrossedBridge
