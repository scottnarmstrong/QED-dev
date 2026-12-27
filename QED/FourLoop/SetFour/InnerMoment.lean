/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerLoop
public import QED.TotalProof.LblLoopMoment
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Group IV(d): the loop momentum integral of four propagators

`ring_moment`: for `D, D' > 0` and matrices `c, c'` the difference of
`tr (H₀ (c₀ - q̸) ⋯ H₃ (c₃ - q̸)) / (q² + D)⁴` and the same expression with `c', D'` is integrable
over `q ∈ ℝ⁴`, and six times its integral is `π²` times the difference of
`N₀ / D² + N₂ / (2 D) - (log D) / 4 * N₄`. One of the two terms alone is not integrable.

The value comes from the word of five propagators: with a unit matrix in the fifth place it is a
word of four propagators over `(q² + s)⁵`, and an integral over `s` lowers the power.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### A unit matrix in the fifth place -/

private theorem ioi_table : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} ∧
    Finset.Ioi (1 : Fin 5) = {2, 3, 4} ∧ Finset.Ioi (2 : Fin 5) = {3, 4} ∧
    Finset.Ioi (3 : Fin 5) = {4} ∧ Finset.Ioi (4 : Fin 5) = ∅ := by decide

private theorem ioi_table' : Finset.Ioi (0 : Fin 4) = {1, 2, 3} ∧
    Finset.Ioi (1 : Fin 4) = {2, 3} ∧ Finset.Ioi (2 : Fin 4) = {3} ∧
    Finset.Ioi (3 : Fin 4) = ∅ := by decide

private noncomputable def F5 (H : Fin 4 → Spin) (a b c d e : Spin) : ℂ :=
  trace (H 0 * a * H 1 * b * H 2 * c * H 3 * d * 1 * e)

private noncomputable def F4 (H : Fin 4 → Spin) (a b c d : Spin) : ℂ :=
  trace (H 0 * a * H 1 * b * H 2 * c * H 3 * d)

private theorem F5_one (H : Fin 4 → Spin) (a b c d : Spin) :
    F5 H a b c d 1 = F4 H a b c d := by simp [F5, F4]

private theorem F5_zero (H : Fin 4 → Spin) (a b c d : Spin) : F5 H a b c d 0 = 0 := by simp [F5]

private theorem word_five (H : Fin 4 → Spin) (S : Fin 5 → Spin) :
    loopWord ![H 0, H 1, H 2, H 3, 1] S = F5 H (S 0) (S 1) (S 2) (S 3) (S 4) := rfl

private theorem word_four (H S : Fin 4 → Spin) :
    ringWord H S = F4 H (S 0) (S 1) (S 2) (S 3) := rfl

private theorem num_two (H c : Fin 4 → Spin) :
    loopNum₂ ![H 0, H 1, H 2, H 3, 1] ![c 0, c 1, c 2, c 3, 1] -
      loopNum₂ ![H 0, H 1, H 2, H 3, 1] ![c 0, c 1, c 2, c 3, 0] = ringWord₂ H c := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ioi_table
  obtain ⟨g0, g1, g2, g3⟩ := ioi_table'
  unfold loopNum₂ ringWord₂
  rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_four, h0, h1, h2, h3, h4, g0, g1, g2, g3]
  simp only [word_five, word_four]
  simp [Function.update_apply, Finset.sum_insert, F5_one, F5_zero]
  abel

private theorem num_four (H c : Fin 4 → Spin) :
    loopNum₄ ![H 0, H 1, H 2, H 3, 1] ![c 0, c 1, c 2, c 3, 1] -
      loopNum₄ ![H 0, H 1, H 2, H 3, 1] ![c 0, c 1, c 2, c 3, 0] = ringWord₄ H := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ioi_table
  unfold loopNum₄ ringWord₄
  rw [Fin.sum_univ_five, Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp only [word_five, word_four]
  simp [Function.update_apply, Finset.sum_insert, h1, h2, h3, h4, F5_one, F5_zero,
    Finset.sum_add_distrib]
  abel

private theorem F5_sub (H : Fin 4 → Spin) (a b c d e : Spin) :
    F5 H a b c d (1 - e) - F5 H a b c d (0 - e) = F4 H a b c d := by
  simp [F5, F4, mul_sub]

/-- The word of four propagators over the fifth power. -/
theorem ring_five (H c : Fin 4 → Spin) {D : ℝ} (hD : 0 < D) :
    Integrable (fun L : Fin 4 → ℝ => ringWord H (fun i => c i - slashE (castE L)) *
        (((sqE L + D) ^ 5 : ℝ) : ℂ)⁻¹) ∧
      24 * ∫ L : Fin 4 → ℝ, ringWord H (fun i => c i - slashE (castE L)) *
          (((sqE L + D) ^ 5 : ℝ) : ℂ)⁻¹ =
        (Real.pi : ℂ) ^ 2 * (2 * ringWord H c / (D : ℂ) ^ 3 + ringWord₂ H c / (2 * (D : ℂ) ^ 2) +
          ringWord₄ H / (4 * (D : ℂ))) := by
  obtain ⟨i1, v1⟩ := lblLoop_word ![H 0, H 1, H 2, H 3, 1] ![c 0, c 1, c 2, c 3, 1] hD
  obtain ⟨i0, v0⟩ := lblLoop_word ![H 0, H 1, H 2, H 3, 1] ![c 0, c 1, c 2, c 3, 0] hD
  have e : (fun L : Fin 4 → ℝ => ringWord H (fun i => c i - slashE (castE L)) *
      (((sqE L + D) ^ 5 : ℝ) : ℂ)⁻¹) = fun L => loopWord ![H 0, H 1, H 2, H 3, 1]
        (fun i => (![c 0, c 1, c 2, c 3, 1] : Fin 5 → Spin) i - slashE (castE L)) *
          (((sqE L + D) ^ 5 : ℝ) : ℂ)⁻¹ - loopWord ![H 0, H 1, H 2, H 3, 1]
        (fun i => (![c 0, c 1, c 2, c 3, 0] : Fin 5 → Spin) i - slashE (castE L)) *
          (((sqE L + D) ^ 5 : ℝ) : ℂ)⁻¹ := by
    funext L
    rw [← sub_mul, word_five, word_five, word_four]
    simp only [Matrix.cons_val]
    rw [F5_sub H]
  rw [e, integral_sub i1 i0]
  refine ⟨i1.sub i0, ?_⟩
  rw [mul_sub, v1, v0, ← num_two, ← num_four]
  have h0 : loopNum₀ ![H 0, H 1, H 2, H 3, 1] ![c 0, c 1, c 2, c 3, 1] = ringWord H c :=
    F5_one H _ _ _ _
  have h1 : loopNum₀ ![H 0, H 1, H 2, H 3, 1] ![c 0, c 1, c 2, c 3, 0] = 0 := F5_zero H _ _ _ _
  rw [h0, h1]
  ring

/-! ### Growth -/

theorem growth_add {n : ℕ} {φ ψ : (Fin 4 → ℝ) → ℂ} (h : LblGrowth n φ)
    (h' : LblGrowth n ψ) : LblGrowth n fun L => φ L + ψ L := by
  have h1 := LblGrowth.sum (Finset.univ : Finset (Fin 2)) (φ := ![φ, ψ]) (n := n) fun i => by
    fin_cases i <;> assumption
  simpa using h1

theorem growth_mul {n m : ℕ} {A B : (Fin 4 → ℝ) → Spin}
    (hA : ∀ i j, LblGrowth n (fun L => A L i j)) (hB : ∀ i j, LblGrowth m (fun L => B L i j))
    (i j : Fin 4) : LblGrowth (n + m) (fun L => (A L * B L) i j) := by
  simp only [Matrix.mul_apply]
  exact LblGrowth.sum _ fun k => (hA i k).mul (hB k j)

theorem growth_const (A : Spin) (i j : Fin 4) : LblGrowth 0 (fun _ => A i j) :=
  LblGrowth.const _

theorem growth_slash (c : Spin) (i j : Fin 4) :
    LblGrowth 1 (fun L => (c - slashE (castE L)) i j) := by
  simp only [Matrix.sub_apply, slashE, castE, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((LblGrowth.const _).mono zero_le_one).sub
    (LblGrowth.sum _ fun μ => (lblGrowth_coord μ).mul (LblGrowth.const _))

private theorem growth_word {n₀ n₁ n₂ n₃ : ℕ} (H : Fin 4 → Spin) {A B C D : (Fin 4 → ℝ) → Spin}
    (hA : ∀ i j, LblGrowth n₀ (fun L => A L i j)) (hB : ∀ i j, LblGrowth n₁ (fun L => B L i j))
    (hC : ∀ i j, LblGrowth n₂ (fun L => C L i j)) (hD : ∀ i j, LblGrowth n₃ (fun L => D L i j)) :
    LblGrowth (n₀ + n₁ + n₂ + n₃) (fun L => F4 H (A L) (B L) (C L) (D L)) := by
  have h := growth_mul (growth_mul (growth_mul (growth_mul (growth_mul (growth_mul (growth_mul
    (growth_const (H 0)) hA) (growth_const (H 1))) hB) (growth_const (H 2))) hC)
      (growth_const (H 3))) hD
  simp only [F4, trace, diag_apply]
  refine (LblGrowth.sum Finset.univ fun i => h i i).mono (by omega)

/-- The word of four propagators grows with order four. -/
theorem growth_ring (H c : Fin 4 → Spin) :
    LblGrowth 4 (fun L => ringWord H fun i => c i - slashE (castE L)) :=
  growth_word H (growth_slash _) (growth_slash _) (growth_slash _) (growth_slash _)

private theorem F4_sub (H : Fin 4 → Spin) (a b c d a' b' c' d' : Spin) :
    F4 H a b c d - F4 H a' b' c' d' = F4 H (a - a') b c d + F4 H a' (b - b') c d +
      F4 H a' b' (c - c') d + F4 H a' b' c' (d - d') := by
  simp only [F4, mul_sub, sub_mul, trace_sub]
  ring

/-- The difference of two words grows with order three. -/
theorem growth_ring_sub (H c c' : Fin 4 → Spin) :
    LblGrowth 3 (fun L => ringWord H (fun i => c i - slashE (castE L)) -
      ringWord H fun i => c' i - slashE (castE L)) := by
  have g (i : Fin 4) := growth_const (c i - c' i)
  have h0 := growth_word H (g 0) (growth_slash (c 1)) (growth_slash (c 2)) (growth_slash (c 3))
  have h1 := growth_word H (growth_slash (c' 0)) (g 1) (growth_slash (c 2)) (growth_slash (c 3))
  have h2 := growth_word H (growth_slash (c' 0)) (growth_slash (c' 1)) (g 2) (growth_slash (c 3))
  have h3 := growth_word H (growth_slash (c' 0)) (growth_slash (c' 1)) (growth_slash (c' 2)) (g 3)
  have h := growth_add (growth_add (growth_add (h0.mono (m := 3) (by norm_num))
    (h1.mono (by norm_num))) (h2.mono (by norm_num))) (h3.mono (by norm_num))
  simp only [word_four, F4_sub, sub_sub_sub_cancel_right]
  exact h

private theorem sqE_nonneg (L : Fin 4 → ℝ) : 0 ≤ sqE L := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The completed square dominates the square of the norm. -/
theorem square_ge {D : ℝ} (h0 : 0 ≤ D) (L : Fin 4 → ℝ) :
    min D 1 / 2 * (1 + ‖L‖) ^ 2 ≤ sqE L + D := by
  have h1 := lblLoop_norm_sq_le L
  rcases le_total D 1 with h | h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (1 - ‖L‖), mul_nonneg h0 (sq_nonneg (1 - ‖L‖)),
      mul_le_mul_of_nonneg_right h (sq_nonneg ‖L‖)]
  · rw [min_eq_right h]
    nlinarith [sq_nonneg (1 - ‖L‖)]

/-- Growth of order three over a denominator of order eight is integrable. -/
theorem growth_three {φ : (Fin 4 → ℝ) → ℂ} (h : LblGrowth 3 φ) {D : ℝ} (hD : 0 < D) :
    Integrable fun L => φ L * (((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ := by
  have hp (L : Fin 4 → ℝ) : 0 < sqE L + D := by linarith [sqE_nonneg L]
  have hs : LblGrowth 2 fun L => ((sqE L + D : ℝ) : ℂ) := by
    have h1 (μ : Fin 4) := (lblGrowth_coord μ).mul (lblGrowth_coord μ)
    have h2 := growth_add (LblGrowth.sum Finset.univ h1) ((LblGrowth.const (D : ℂ)).mono
      (Nat.zero_le _))
    have e : (fun L : Fin 4 → ℝ => ((sqE L + D : ℝ) : ℂ)) =
        fun L => ∑ i, (L i : ℂ) * L i + D := by
      funext L
      simp [sqE, sq]
    rw [e]
    exact h2
  have hm : 0 < min D 1 := lt_min hD one_pos
  refine ((h.mul hs).integrable (c := (min D 1 / 2) ^ 5) (g := fun L => (sqE L + D) ^ 5)
    ((lblLoop_continuous_sqE.add continuous_const).pow 5) (by positivity) fun L => ?_).congr
    (.of_forall fun L => ?_)
  · calc _ = (min D 1 / 2 * (1 + ‖L‖) ^ 2) ^ 5 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (square_ge hD.le L) 5
  · have h1 : ((sqE L + D : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hp L).ne'
    simp only [ofReal_pow]
    field_simp

/-! ### The fourth power -/

/-- The value of one word, up to a constant which cancels in differences. -/
noncomputable def ringValue (H c : Fin 4 → Spin) (D : ℝ) : ℂ :=
  ringWord H c / (D : ℂ) ^ 2 + ringWord₂ H c / (2 * D) - (Real.log D : ℂ) / 4 * ringWord₄ H

private theorem drop_le (H c : Fin 4 → Spin) {D D' : ℝ} (hD : 0 < D) (hDD : D ≤ D') :
    Integrable (fun L : Fin 4 → ℝ => ringWord H (fun i => c i - slashE (castE L)) *
        ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ - (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹)) ∧
      6 * ∫ L : Fin 4 → ℝ, ringWord H (fun i => c i - slashE (castE L)) *
          ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ - (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹) =
        (Real.pi : ℂ) ^ 2 * (ringValue H c D - ringValue H c D') := by
  set φ : (Fin 4 → ℝ) → ℂ := fun L => ringWord H fun i => c i - slashE (castE L) with hφ
  have hφc : Continuous φ := (growth_ring H c).1
  have hpos {s : ℝ} (hs : D ≤ s) (L : Fin 4 → ℝ) : 0 < sqE L + s := by linarith [sqE_nonneg L]
  -- the integral over the constant in the denominator
  have hs (L : Fin 4 → ℝ) : φ L * ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ - (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹) =
      ∫ s in Ioc D D', φ L * (4 * (((sqE L + s) ^ 5 : ℝ) : ℂ)⁻¹) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hDD]
    congr 1
    have hd : ∀ s ∈ uIcc D D', HasDerivAt (fun s : ℝ => -(((sqE L + s) ^ 4 : ℝ) : ℂ)⁻¹)
        (4 * (((sqE L + s) ^ 5 : ℝ) : ℂ)⁻¹) s := by
      intro s hs
      rw [uIcc_of_le hDD] at hs
      have h0 := (hpos hs.1 L).ne'
      have h := ((((hasDerivAt_id s).const_add (sqE L)).pow 4).inv (pow_ne_zero 4 h0)).neg
      have h2 := h.ofReal_comp
      simp only [Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, id, ofReal_neg, ofReal_inv] at h2
      refine h2.congr_deriv ?_
      have h0' : ((sqE L : ℂ) + s) ≠ 0 := by exact_mod_cast h0
      push_cast
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_]
    · ring
    · refine ContinuousOn.intervalIntegrable fun s hs => ?_
      rw [uIcc_of_le hDD] at hs
      have h0 : (((sqE L + s) ^ 5 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_pos (hpos hs.1 L) 5).ne'
      exact (continuousAt_const.mul ((by fun_prop : ContinuousAt
        (fun s : ℝ => (((sqE L + s) ^ 5 : ℝ) : ℂ)) s).inv₀ h0)).continuousWithinAt
  have hi : Integrable (fun p : (Fin 4 → ℝ) × ℝ => φ p.1 * (4 * (((sqE p.1 + p.2) ^ 5 : ℝ) : ℂ)⁻¹))
      (volume.prod (volume.restrict (Ioc D D'))) := by
    have h1 := ((ring_five H c hD).1.norm.const_mul 4).mul_prod
      (integrable_const (μ := volume.restrict (Ioc D D')) (1 : ℝ))
    refine h1.mono' ?_ ?_
    · refine (Measurable.mul (hφc.measurable.comp measurable_fst) (measurable_const.mul
        (Measurable.inv ?_))).aestronglyMeasurable
      have := lblLoop_continuous_sqE
      exact (by fun_prop : Continuous fun p : (Fin 4 → ℝ) × ℝ =>
        (((sqE p.1 + p.2) ^ 5 : ℝ) : ℂ)).measurable
    · rw [← Measure.restrict_univ (μ := (volume : Measure (Fin 4 → ℝ))), Measure.prod_restrict]
      refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)).mpr
        (.of_forall fun p hp => ?_)
      have hp2 : D ≤ p.2 := hp.2.1.le
      have h0 := hpos le_rfl p.1
      have h2 : (sqE p.1 + D) ^ 5 ≤ (sqE p.1 + p.2) ^ 5 := pow_le_pow_left₀ h0.le (by linarith) 5
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_real, norm_real,
        Real.norm_of_nonneg (pow_pos h0 5).le, Real.norm_of_nonneg (pow_pos (hpos hp2 p.1) 5).le]
      norm_num
      calc _ ≤ ‖φ p.1‖ * (4 * ((sqE p.1 + D) ^ 5)⁻¹) := by
            gcongr
        _ = _ := by ring
  rw [show (fun L : Fin 4 → ℝ => ringWord H (fun i => c i - slashE (castE L)) *
    ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ - (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹)) = _ from funext hs]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  have hin : ∀ s ∈ Ioc D D', ∫ L, φ L * (4 * (((sqE L + s) ^ 5 : ℝ) : ℂ)⁻¹) =
      (Real.pi : ℂ) ^ 2 / 6 * (2 * ringWord H c / (s : ℂ) ^ 3 + ringWord₂ H c / (2 * (s : ℂ) ^ 2) +
          ringWord₄ H / (4 * (s : ℂ))) := by
    intro s hs
    have h := (ring_five H c (hD.trans_le hs.1.le)).2
    calc _ = 4 * ∫ L, φ L * (((sqE L + s) ^ 5 : ℝ) : ℂ)⁻¹ := by
          rw [← integral_const_mul]
          congr 1 with L
          ring
      _ = 1 / 6 * (24 * ∫ L, φ L * (((sqE L + s) ^ 5 : ℝ) : ℂ)⁻¹) := by ring
      _ = _ := by rw [h]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hin, integral_const_mul,
    ← intervalIntegral.integral_of_le hDD]
  have hd : ∀ s ∈ uIcc D D', HasDerivAt (fun s : ℝ => -ringValue H c s)
      (2 * ringWord H c / (s : ℂ) ^ 3 + ringWord₂ H c / (2 * (s : ℂ) ^ 2) +
          ringWord₄ H / (4 * (s : ℂ))) s := by
    intro s hs
    rw [uIcc_of_le hDD] at hs
    have h0 : s ≠ 0 := (hD.trans_le hs.1).ne'
    have h0' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
    have h2 := (hasDerivAt_const s (ringWord H c)).fun_div (h1.fun_pow 2) (pow_ne_zero 2 h0')
    have h3 := (hasDerivAt_const s (ringWord₂ H c)).fun_div (h1.const_mul 2)
      (mul_ne_zero two_ne_zero h0')
    have h4 := (((Real.hasDerivAt_log h0).ofReal_comp).div_const 4).mul_const (ringWord₄ H)
    refine (((h2.fun_add h3).fun_sub h4).fun_neg).congr_deriv ?_
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_]
  · ring
  · refine ContinuousOn.intervalIntegrable fun s hs => ?_
    rw [uIcc_of_le hDD] at hs
    have h0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hD.trans_le hs.1).ne'
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := simp [h0])

/-- **Two denominators**: the same word over the fourth powers of two completed squares. -/
theorem ring_drop (H c : Fin 4 → Spin) {D D' : ℝ} (hD : 0 < D) (hD' : 0 < D') :
    Integrable (fun L : Fin 4 → ℝ => ringWord H (fun i => c i - slashE (castE L)) *
        ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ - (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹)) ∧
      6 * ∫ L : Fin 4 → ℝ, ringWord H (fun i => c i - slashE (castE L)) *
          ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ - (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹) =
        (Real.pi : ℂ) ^ 2 * (ringValue H c D - ringValue H c D') := by
  rcases le_total D D' with h | h
  · exact drop_le H c hD h
  · obtain ⟨i, v⟩ := drop_le H c hD' h
    have e : (fun L : Fin 4 → ℝ => ringWord H (fun i => c i - slashE (castE L)) *
        ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ - (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹)) = fun L =>
        -(ringWord H (fun i => c i - slashE (castE L)) *
          ((((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹ - (((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹)) := by
      funext L
      ring
    rw [e, integral_neg]
    refine ⟨i.neg, ?_⟩
    rw [mul_neg, v]
    ring

/-- **Two words** over the fourth power of the same completed square. -/
theorem ring_sub (H c c' : Fin 4 → Spin) {D : ℝ} (hD : 0 < D) :
    Integrable (fun L : Fin 4 → ℝ => (ringWord H (fun i => c i - slashE (castE L)) -
        ringWord H fun i => c' i - slashE (castE L)) * (((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹) ∧
      6 * ∫ L : Fin 4 → ℝ, (ringWord H (fun i => c i - slashE (castE L)) -
          ringWord H fun i => c' i - slashE (castE L)) * (((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ =
        (Real.pi : ℂ) ^ 2 * (ringValue H c D - ringValue H c' D) := by
  have hi := growth_three (growth_ring_sub H c c') hD
  refine ⟨hi, ?_⟩
  set ψ : (Fin 4 → ℝ) → ℂ := fun L => ringWord H (fun i => c i - slashE (castE L)) -
    ringWord H fun i => c' i - slashE (castE L) with hψ
  have hψc : Continuous ψ := (growth_ring_sub H c c').1
  have hn (n : ℕ) : 0 < D + n := by positivity
  have hp (n : ℕ) (L : Fin 4 → ℝ) : 0 < sqE L + (D + n) := by linarith [sqE_nonneg L, hn n]
  have hcs (E : ℝ) : Continuous fun L => ((sqE L + E) ^ 4 : ℝ) :=
    (lblLoop_continuous_sqE.add continuous_const).pow 4
  have hcast : Filter.Tendsto (fun n : ℕ => D + (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) L => ψ L * ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ -
      (((sqE L + (D + n)) ^ 4 : ℝ) : ℂ)⁻¹)) (f := fun L => ψ L * (((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹)
    (fun L => ‖ψ L * (((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹‖) (μ := volume) ?_ hi.norm ?_ ?_
  · have hv (n : ℕ) : 6 * ∫ L, ψ L * ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ -
        (((sqE L + (D + n)) ^ 4 : ℝ) : ℂ)⁻¹) = (Real.pi : ℂ) ^ 2 *
          (ringValue H c D - ringValue H c' D -
            ((ringWord H c - ringWord H c') / ((D + n : ℝ) : ℂ) ^ 2
            + (ringWord₂ H c - ringWord₂ H c') / (2 * ((D + n : ℝ) : ℂ)))) := by
      obtain ⟨i1, v1⟩ := ring_drop H c hD (hn n)
      obtain ⟨i2, v2⟩ := ring_drop H c' hD (hn n)
      simp only [hψ, sub_mul]
      rw [integral_sub i1 i2, mul_sub, v1, v2]
      simp only [ringValue]
      ring
    have hz : Filter.Tendsto (fun n : ℕ => (((D + n : ℝ) : ℂ))⁻¹) Filter.atTop (nhds 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hcast)
      simpa [Function.comp_def] using h
    have hr := (((hz.pow 2).const_mul (ringWord H c - ringWord H c')).add
      (hz.const_mul ((ringWord₂ H c - ringWord₂ H c') / 2))).const_sub
        (ringValue H c D - ringValue H c' D) |>.const_mul ((Real.pi : ℂ) ^ 2)
    have hl := hlim.const_mul 6
    simp only [hv] at hl
    refine tendsto_nhds_unique hl ((hr.congr fun n => ?_).trans (by simp))
    ring
  · intro n
    refine (hψc.measurable.mul (Measurable.sub ?_ ?_)).aestronglyMeasurable
    · exact (continuous_ofReal.comp (hcs D)).measurable.inv
    · exact (continuous_ofReal.comp (hcs (D + n))).measurable.inv
  · refine fun n => .of_forall fun L => ?_
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h0 : 0 < sqE L + D := by linarith [sqE_nonneg L]
    have h1 : ((sqE L + (D + n)) ^ 4)⁻¹ ≤ ((sqE L + D) ^ 4)⁻¹ :=
      inv_anti₀ (pow_pos h0 4) (pow_le_pow_left₀ h0.le (by linarith [Nat.cast_nonneg (α := ℝ) n]) 4)
    have h2 : 0 ≤ ((sqE L + (D + n)) ^ 4)⁻¹ := (inv_pos.mpr (pow_pos (hp n L) 4)).le
    rw [← ofReal_inv, ← ofReal_inv, ← ofReal_sub, norm_real, norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    linarith
  · refine .of_forall fun L => ?_
    have h1 : Filter.Tendsto (fun n : ℕ => ((sqE L + (D + n)) ^ 4)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by norm_num)).comp
        (Filter.tendsto_atTop_add_const_left _ _ hcast))
    have h2 := (((Complex.continuous_ofReal.tendsto 0).comp h1).const_sub
      ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹)).const_mul (ψ L)
    simpa [Function.comp_def] using h2

/-- **The loop momentum integral of four propagators** as a difference of two terms. -/
theorem ring_moment (H c c' : Fin 4 → Spin) {D D' : ℝ} (hD : 0 < D) (hD' : 0 < D') :
    Integrable (fun L : Fin 4 → ℝ =>
        ringWord H (fun i => c i - slashE (castE L)) * (((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ -
          ringWord H (fun i => c' i - slashE (castE L)) * (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹) ∧
      6 * ∫ L : Fin 4 → ℝ,
          (ringWord H (fun i => c i - slashE (castE L)) * (((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ -
            ringWord H (fun i => c' i - slashE (castE L)) * (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹) =
        (Real.pi : ℂ) ^ 2 * (ringValue H c D - ringValue H c' D') := by
  obtain ⟨i1, v1⟩ := ring_drop H c hD hD'
  obtain ⟨i2, v2⟩ := ring_sub H c c' hD'
  have e : (fun L : Fin 4 → ℝ =>
      ringWord H (fun i => c i - slashE (castE L)) * (((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ -
        ringWord H (fun i => c' i - slashE (castE L)) * (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹) = fun L =>
      ringWord H (fun i => c i - slashE (castE L)) *
          ((((sqE L + D) ^ 4 : ℝ) : ℂ)⁻¹ - (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹) +
        (ringWord H (fun i => c i - slashE (castE L)) -
          ringWord H fun i => c' i - slashE (castE L)) * (((sqE L + D') ^ 4 : ℝ) : ℂ)⁻¹ := by
    funext L
    ring
  rw [e, integral_add i1 i2]
  refine ⟨i1.add i2, ?_⟩
  rw [mul_add, v1, v2]
  ring

end QED.FourLoop.InnerLight

end
