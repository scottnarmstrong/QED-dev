/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblAvgPair
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Averages over the unit disc

The normalized average `dirAvg` over the unit disc is the average over the direction of a unit
vector of `ℝ⁴`, for functions of two of its components (`integral_pairInv`).

* `dirAvg_reflect`: invariance under reflections of the plane;
* `dirAvg_inv`: the average of `1 / (A + i (α x + β y))` is `2 / (A + √(A² + α² + β²))`;
* `dirAvg_inv_sq`: the average of `1 / (A + i (α x + β y))²` is `2 / (S (A + S))` with the same root
  `S`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Complex

namespace QED.TotalProof.Lbl

/-- The normalized average over the unit disc, the average over the directions of the axis. -/
noncomputable def dirAvg (f : ℝ × ℝ → ℂ) : ℂ := (Real.pi : ℂ)⁻¹ * ∫ p in disc, f p

theorem integrableOn_disc {f : ℝ × ℝ → ℂ} (hf : Continuous f) : IntegrableOn f disc := by
  refine (hf.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))))
    |>.mono_set fun p hp => ?_
  have h : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  exact ⟨abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg p.2])),
    abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg p.1]))⟩

theorem dirAvg_add {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    dirAvg (fun p => f p + g p) = dirAvg f + dirAvg g := by
  rw [dirAvg, integral_add (integrableOn_disc hf) (integrableOn_disc hg), mul_add]; rfl

theorem dirAvg_sub {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    dirAvg (fun p => f p - g p) = dirAvg f - dirAvg g := by
  rw [dirAvg, integral_sub (integrableOn_disc hf) (integrableOn_disc hg), mul_sub]; rfl

theorem dirAvg_const_mul (c : ℂ) (f : ℝ × ℝ → ℂ) :
    dirAvg (fun p => c * f p) = c * dirAvg f := by
  rw [dirAvg, integral_const_mul, mul_left_comm]; rfl

/-- The integral over the disc is invariant under reflections of the plane. -/
theorem setIntegral_disc_reflect (f : ℝ × ℝ → ℂ) {t s : ℝ} (h : t ^ 2 + s ^ 2 = 1) :
    ∫ p in disc, f (t * p.1 + s * p.2, s * p.1 - t * p.2) = ∫ p in disc, f p := by
  have key (g : ℝ × ℝ → ℂ) : ∫ p in disc, g p = ∫ z in Metric.ball (0 : ℂ) 1, g (z.re, z.im) := by
    have h1 := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding g disc
    have h2 : Complex.measurableEquivRealProd ⁻¹' disc = Metric.ball (0 : ℂ) 1 := by
      ext z
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm,
        Complex.normSq_apply, ← sq, ← sq]
      rfl
    rw [h2] at h1
    exact h1.symm
  have hc : ‖(⟨t, s⟩ : ℂ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.normSq_mk]
    linarith
  let R : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (rotation ⟨⟨t, s⟩, mem_sphere_zero_iff_norm.2 hc⟩)
  have hR (z : ℂ) : R z = ⟨t * z.re + s * z.im, s * z.re - t * z.im⟩ := by
    change (⟨t, s⟩ : ℂ) * (starRingEnd ℂ) z = _
    apply Complex.ext
    · simp
    · simp; ring
  rw [key, key]
  have h3 := R.measurePreserving.setIntegral_preimage_emb R.toMeasurableEquiv.measurableEmbedding
    (fun z => f (z.re, z.im)) (Metric.ball 0 1)
  have h4 : R ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext z
    simp
  rw [h4] at h3
  simpa only [hR] using h3

theorem dirAvg_reflect (f : ℝ × ℝ → ℂ) {t s : ℝ} (h : t ^ 2 + s ^ 2 = 1) :
    dirAvg (fun p => f (t * p.1 + s * p.2, s * p.1 - t * p.2)) = dirAvg f := by
  rw [dirAvg, setIntegral_disc_reflect f h]; rfl

/-- The average of a function of the first component. -/
theorem dirAvg_fst {f : ℝ → ℂ} (hf : Continuous f) : dirAvg (fun p => f p.1) =
    (Real.pi : ℂ)⁻¹ * ∫ x in (-1 : ℝ)..1, ((2 * √(1 - x ^ 2) : ℝ) : ℂ) * f x := by
  have hI := (integrableOn_disc (f := fun p => f p.1) (by fun_prop)).integrable_indicator
    measurableSet_disc
  have h1 (x : ℝ) : ∫ y, disc.indicator (fun p => f p.1) (x, y) =
      ((2 * √(1 - x ^ 2) : ℝ) : ℂ) * f x := by
    have h2 (y : ℝ) : disc.indicator (fun p => f p.1) (x, y) =
        (Ioo (-√(1 - x ^ 2)) √(1 - x ^ 2)).indicator (fun _ => f x) y := by
      have : (x, y) ∈ disc ↔ y ∈ Ioo (-√(1 - x ^ 2)) √(1 - x ^ 2) := by
        rw [mem_Ioo, ← Real.sq_lt, lt_sub_iff_add_lt']; rfl
      by_cases h : (x, y) ∈ disc
      · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.2 h'))]
    simp only [h2]
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (1 - x ^ 2)]), Complex.real_smul]
    congr 2
    ring
  rw [dirAvg, ← integral_indicator measurableSet_disc, Measure.volume_eq_prod,
    integral_prod _ hI]
  simp only [h1]
  rw [intervalIntegral.integral_of_le (by norm_num),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  have : 1 - x ^ 2 ≤ 0 := by
    by_contra h
    have := abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 (by linarith))
    exact hx ⟨this.1, this.2.le⟩
  rw [Real.sqrt_eq_zero_of_nonpos this]
  simp

theorem dirAvg_one : dirAvg (fun _ => 1) = 1 := by
  rw [dirAvg_fst continuous_const]
  simp only [mul_one, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    integral_sqrt_one_sub_sq]
  rw [mul_div_cancel₀ _ two_ne_zero, inv_mul_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero)]

/-! ### Two elementary integrals -/

section Elementary

variable {A B : ℝ}

/-- The angle in the primitives. -/
private noncomputable def discArg (A S x : ℝ) : ℝ := S * x / (A * √(1 - x ^ 2))

private theorem tendsto_discArg {S : ℝ} (hA : 0 < A) (hS : 0 < S) :
    Tendsto (discArg A S) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun x : ℝ => A * √(1 - x ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun x : ℝ => A * √(1 - x ^ 2)) 1 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      exact mul_pos hA (Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2]))
  have h2 : Tendsto (fun x : ℝ => S * x) (𝓝[<] 1) (𝓝 S) := by
    have : ContinuousAt (fun x : ℝ => S * x) 1 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [discArg, div_eq_mul_inv] using!
    h2.pos_mul_atTop hS (tendsto_inv_nhdsGT_zero.comp h1)

private theorem tendsto_arctan_discArg {S : ℝ} (hA : 0 < A) (hS : 0 < S) :
    Tendsto (fun x => Real.arctan (discArg A S x)) (𝓝[<] 1) (𝓝 (Real.pi / 2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_discArg hA hS)

private theorem tendsto_arctan_discArg' {S : ℝ} (hA : 0 < A) (hS : 0 < S) :
    Tendsto (fun x => Real.arctan (discArg A S x)) (𝓝[>] (-1)) (𝓝 (-(Real.pi / 2))) := by
  have h := ((tendsto_arctan_discArg hA hS).comp (tendsto_neg_nhdsGT_neg (a := (1 : ℝ)))).neg
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, discArg, neg_sq, mul_neg, neg_div, Real.arctan_neg, neg_neg]

private theorem hasDerivAt_arctan_discArg {S x : ℝ} (hA : 0 < A) (hS : S ^ 2 = A ^ 2 + B ^ 2)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => Real.arctan (discArg A S x))
      (S * A / (√(1 - x ^ 2) * (A ^ 2 + B ^ 2 * x ^ 2))) x := by
  have hx' : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hw : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hx'
  have hw2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hx'.le
  have h1 : HasDerivAt (fun x : ℝ => √(1 - x ^ 2)) (-x / √(1 - x ^ 2)) x := by
    have := HasDerivAt.sqrt ((hasDerivAt_pow 2 x).const_sub 1) hx'.ne'
    convert! this using 1
    field_simp
    norm_num
    ring
  have h2 := (((hasDerivAt_id x).const_mul S).div (h1.const_mul A) (mul_pos hA hw).ne').arctan
  refine h2.congr_deriv ?_
  simp only [id, Pi.div_apply]
  set w := √(1 - x ^ 2)
  have hE : 0 < A ^ 2 + B ^ 2 * x ^ 2 := by positivity
  have hE' : 0 < A ^ 2 * w ^ 2 + S ^ 2 * x ^ 2 := by positivity
  have e1 : A ^ 2 * w ^ 2 + S ^ 2 * x ^ 2 = A ^ 2 + B ^ 2 * x ^ 2 := by rw [hw2, hS]; ring
  have e2 : 1 + (S * x / (A * w)) ^ 2 = (A ^ 2 + B ^ 2 * x ^ 2) / (A * w) ^ 2 := by
    rw [← e1]; field_simp
  rw [e2]
  field_simp
  linear_combination S * hw2

/-- The common form of both integrals: a primitive with three coefficients. -/
private theorem integral_disc_primitive {S : ℝ} (hA : 0 < A) (hS0 : 0 < S)
    (hS : S ^ 2 = A ^ 2 + B ^ 2) (α β γ : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x ∈ Ioo (-1 : ℝ) 1, √(1 - x ^ 2) * f x * (A ^ 2 + B ^ 2 * x ^ 2) ^ 2 =
      α * (A ^ 2 - (2 * A ^ 2 + B ^ 2) * x ^ 2) + β * (A ^ 2 + B ^ 2 * x ^ 2) ^ 2 +
        γ * (S * A * (A ^ 2 + B ^ 2 * x ^ 2))) :
    ∫ x in (-1 : ℝ)..1, f x = Real.pi * (β + γ) := by
  have hE (x : ℝ) : 0 < A ^ 2 + B ^ 2 * x ^ 2 := by positivity
  have hc : Continuous fun x : ℝ => x * √(1 - x ^ 2) / (A ^ 2 + B ^ 2 * x ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun x => (hE x).ne'
  have hd (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun x => α * (x * √(1 - x ^ 2) / (A ^ 2 + B ^ 2 * x ^ 2)) +
        β * Real.arcsin x + γ * Real.arctan (discArg A S x)) (f x) x := by
    have hx' : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hw : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hx'
    have hw2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hx'.le
    have h1 : HasDerivAt (fun x : ℝ => √(1 - x ^ 2)) (-x / √(1 - x ^ 2)) x := by
      have := HasDerivAt.sqrt ((hasDerivAt_pow 2 x).const_sub 1) hx'.ne'
      convert! this using 1
      field_simp
      norm_num
      ring
    have h2 : HasDerivAt (fun x : ℝ => A ^ 2 + B ^ 2 * x ^ 2) (B ^ 2 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (B ^ 2)).const_add (A ^ 2)
    have h3 := ((((hasDerivAt_id x).mul h1).div h2 (hE x).ne').const_mul α).add
      ((Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).const_mul β)
    refine (h3.add ((hasDerivAt_arctan_discArg hA hS hx).const_mul γ)).congr_deriv ?_
    have hfx : f x = (α * (A ^ 2 - (2 * A ^ 2 + B ^ 2) * x ^ 2) +
        β * (A ^ 2 + B ^ 2 * x ^ 2) ^ 2 + γ * (S * A * (A ^ 2 + B ^ 2 * x ^ 2))) /
          (√(1 - x ^ 2) * (A ^ 2 + B ^ 2 * x ^ 2) ^ 2) := by
      rw [← h x hx]
      have := (hE x).ne'
      field_simp
    rw [hfx]
    simp only [id, Pi.mul_apply]
    have := (hE x).ne'
    field_simp
    rw [hw2]
    ring
  have ha (l : Filter ℝ) (a : ℝ) (hl : l ≤ 𝓝 a) (h0 : 1 - a ^ 2 = 0) :
      Tendsto (fun x => α * (x * √(1 - x ^ 2) / (A ^ 2 + B ^ 2 * x ^ 2)) + β * Real.arcsin x) l
        (𝓝 (β * Real.arcsin a)) := by
    have := ((hc.const_mul α).add (Real.continuous_arcsin.const_mul β)).tendsto a
    simp only [Pi.add_apply] at this
    rw [h0, Real.sqrt_zero, mul_zero, zero_div, mul_zero, zero_add] at this
    exact this.mono_left hl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num) hd
    (hf.intervalIntegrable _ _)
    ((ha _ (-1) nhdsWithin_le_nhds (by norm_num)).add
      ((tendsto_arctan_discArg' hA hS0).const_mul γ))
    ((ha _ 1 nhdsWithin_le_nhds (by norm_num)).add
      ((tendsto_arctan_discArg hA hS0).const_mul γ)), Real.arcsin_neg, Real.arcsin_one]
  ring

private theorem integral_even {g : ℝ → ℂ} (hg : Continuous g) {f : ℝ → ℝ}
    (h : ∀ x, g x + g (-x) = ((2 * f x : ℝ) : ℂ)) :
    ∫ x in (-1 : ℝ)..1, g x = ((∫ x in (-1 : ℝ)..1, f x : ℝ) : ℂ) := by
  have h1 : ∫ x in (-1 : ℝ)..1, g (-x) = ∫ x in (-1 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have h2 : (∫ x in (-1 : ℝ)..1, g x) + ∫ x in (-1 : ℝ)..1, g (-x) =
      2 * ((∫ x in (-1 : ℝ)..1, f x : ℝ) : ℂ) := by
    have hg' : Continuous fun x => g (-x) := hg.comp continuous_neg
    rw [← intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)]
    simp only [h, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      ofReal_mul, ofReal_ofNat]
  rw [h1, ← two_mul] at h2
  exact mul_left_cancel₀ two_ne_zero h2

theorem add_I_mul_ne_zero (hA : 0 < A) (r : ℝ) : (A : ℂ) + I * r ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this
  exact hA.ne' this

/-- The average of `1 / (A + i B x)`. -/
private theorem dirAvg_inv_fst (hA : 0 < A) (hB : 0 < B) :
    dirAvg (fun p => 1 / ((A : ℂ) + I * ((B * p.1 : ℝ) : ℂ))) =
      ((2 / (A + √(A ^ 2 + B ^ 2)) : ℝ) : ℂ) := by
  have hne (x : ℝ) := add_I_mul_ne_zero hA (B * x)
  have hE (x : ℝ) : 0 < A ^ 2 + B ^ 2 * x ^ 2 := by positivity
  have hc : Continuous fun x : ℝ => 1 / ((A : ℂ) + I * ((B * x : ℝ) : ℂ)) :=
    continuous_const.div (by fun_prop) hne
  have hS0 : 0 < √(A ^ 2 + B ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hS : √(A ^ 2 + B ^ 2) ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  have hc' : Continuous fun x : ℝ => ((2 * √(1 - x ^ 2) : ℝ) : ℂ) *
      (1 / ((A : ℂ) + I * ((B * x : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.comp (by fun_prop)).mul hc
  have hcf : Continuous fun x : ℝ => 2 * √(1 - x ^ 2) * A / (A ^ 2 + B ^ 2 * x ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun x => (hE x).ne'
  rw [dirAvg_fst hc, integral_even (f := fun x => 2 * √(1 - x ^ 2) * A / (A ^ 2 + B ^ 2 * x ^ 2))
    hc' ?_,
    integral_disc_primitive hA hS0 hS 0 (-(2 * A / B ^ 2)) (2 * √(A ^ 2 + B ^ 2) / B ^ 2)
      hcf ?_]
  · rw [← ofReal_inv, ← ofReal_mul]
    congr 1
    set S := √(A ^ 2 + B ^ 2)
    have := Real.pi_ne_zero
    field_simp
    linear_combination hS
  · intro x hx
    have hw2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
    have := (hE x).ne'
    set S := √(A ^ 2 + B ^ 2)
    set w := √(1 - x ^ 2)
    field_simp
    rw [hw2, hS]
    ring
  · intro x
    have h1 := hne x
    have h2 : (A : ℂ) + I * ((B * -x : ℝ) : ℂ) ≠ 0 := hne (-x)
    have h3 : ((A ^ 2 + B ^ 2 * x ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hE x).ne'
    rw [neg_sq, ← mul_add, div_add_div _ _ h1 h2,
      show 2 * (2 * √(1 - x ^ 2) * A / (A ^ 2 + B ^ 2 * x ^ 2)) =
      2 * √(1 - x ^ 2) * (2 * A / (A ^ 2 + B ^ 2 * x ^ 2)) by ring,
      ofReal_mul (2 * √(1 - x ^ 2))]
    congr 1
    rw [ofReal_div, div_eq_div_iff (mul_ne_zero h1 h2) h3]
    push_cast
    linear_combination (2 * (A : ℂ) * B ^ 2 * x ^ 2) * I_sq

/-- The average of `1 / (A + i B x)²`. -/
private theorem dirAvg_inv_sq_fst (hA : 0 < A) (hB : 0 < B) :
    dirAvg (fun p => 1 / ((A : ℂ) + I * ((B * p.1 : ℝ) : ℂ)) ^ 2) =
      ((2 / (√(A ^ 2 + B ^ 2) * (A + √(A ^ 2 + B ^ 2))) : ℝ) : ℂ) := by
  have hne (x : ℝ) := add_I_mul_ne_zero hA (B * x)
  have hE (x : ℝ) : 0 < A ^ 2 + B ^ 2 * x ^ 2 := by positivity
  have hc : Continuous fun x : ℝ => 1 / ((A : ℂ) + I * ((B * x : ℝ) : ℂ)) ^ 2 :=
    continuous_const.div (by fun_prop) fun x => pow_ne_zero 2 (hne x)
  have hS0 : 0 < √(A ^ 2 + B ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hS : √(A ^ 2 + B ^ 2) ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  have hc' : Continuous fun x : ℝ => ((2 * √(1 - x ^ 2) : ℝ) : ℂ) *
      (1 / ((A : ℂ) + I * ((B * x : ℝ) : ℂ)) ^ 2) :=
    (Complex.continuous_ofReal.comp (by fun_prop)).mul hc
  have hcf : Continuous fun x : ℝ =>
      2 * √(1 - x ^ 2) * (A ^ 2 - B ^ 2 * x ^ 2) / (A ^ 2 + B ^ 2 * x ^ 2) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun x => (pow_pos (hE x) 2).ne'
  rw [dirAvg_fst hc, integral_even
    (f := fun x => 2 * √(1 - x ^ 2) * (A ^ 2 - B ^ 2 * x ^ 2) / (A ^ 2 + B ^ 2 * x ^ 2) ^ 2)
    hc' ?_,
    integral_disc_primitive hA hS0 hS 2 (2 / B ^ 2) (-(2 * A / (√(A ^ 2 + B ^ 2) * B ^ 2)))
      hcf ?_]
  · rw [← ofReal_inv, ← ofReal_mul]
    congr 1
    set S := √(A ^ 2 + B ^ 2)
    have := Real.pi_ne_zero
    field_simp
    linear_combination hS
  · intro x hx
    have hw2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
    have := (hE x).ne'
    set S := √(A ^ 2 + B ^ 2)
    set w := √(1 - x ^ 2)
    field_simp
    rw [hw2]
    ring
  · intro x
    have h1 := pow_ne_zero 2 (hne x)
    have h2 : ((A : ℂ) + I * ((B * -x : ℝ) : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (hne (-x))
    have h3 : (((A ^ 2 + B ^ 2 * x ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (pow_pos (hE x) 2).ne'
    rw [neg_sq, ← mul_add, div_add_div _ _ h1 h2,
      show 2 * (2 * √(1 - x ^ 2) * (A ^ 2 - B ^ 2 * x ^ 2) / (A ^ 2 + B ^ 2 * x ^ 2) ^ 2) =
      2 * √(1 - x ^ 2) * (2 * (A ^ 2 - B ^ 2 * x ^ 2) / (A ^ 2 + B ^ 2 * x ^ 2) ^ 2) by ring,
      ofReal_mul (2 * √(1 - x ^ 2))]
    congr 1
    rw [ofReal_div, div_eq_div_iff (mul_ne_zero h1 h2) h3]
    have e : ((A : ℂ) + I * ((B * x : ℝ) : ℂ)) * ((A : ℂ) + I * ((B * -x : ℝ) : ℂ)) =
        (A : ℂ) ^ 2 + B ^ 2 * x ^ 2 := by
      push_cast
      linear_combination (-(B : ℂ) ^ 2 * x ^ 2) * I_sq
    rw [← mul_pow ((A : ℂ) + I * _), e]
    push_cast
    linear_combination (2 * (B : ℂ) ^ 2 * x ^ 2 * ((A : ℂ) ^ 2 + B ^ 2 * x ^ 2) ^ 2) * I_sq

/-- Reduction of a function of one linear form to the first component. -/
private theorem dirAvg_linear (f : ℝ → ℂ) {α β : ℝ} (h : 0 < α ^ 2 + β ^ 2) :
    dirAvg (fun p => f (α * p.1 + β * p.2)) = dirAvg (fun p => f (√(α ^ 2 + β ^ 2) * p.1)) := by
  have hn : 0 < √(α ^ 2 + β ^ 2) := Real.sqrt_pos.2 h
  have hn2 : √(α ^ 2 + β ^ 2) ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt h.le
  set n := √(α ^ 2 + β ^ 2)
  rw [← dirAvg_reflect (fun p => f (n * p.1)) (t := α / n) (s := β / n)
    (by rw [div_pow, div_pow, ← add_div, ← hn2, div_self (pow_pos hn 2).ne'])]
  congr 1
  funext p
  congr 1
  field_simp

/-- The average of `1 / (A + i (α x + β y))`. -/
theorem dirAvg_inv {α β : ℝ} (hA : 0 < A) (h : 0 < α ^ 2 + β ^ 2) :
    dirAvg (fun p => 1 / ((A : ℂ) + I * ((α * p.1 + β * p.2 : ℝ) : ℂ))) =
      ((2 / (A + √(A ^ 2 + (α ^ 2 + β ^ 2))) : ℝ) : ℂ) := by
  rw [dirAvg_linear (fun r => 1 / ((A : ℂ) + I * (r : ℂ))) h,
    dirAvg_inv_fst hA (Real.sqrt_pos.2 h), Real.sq_sqrt h.le]

/-- The average of `1 / (A + i (α x + β y))²`. -/
theorem dirAvg_inv_sq {α β : ℝ} (hA : 0 < A) (h : 0 < α ^ 2 + β ^ 2) :
    dirAvg (fun p => 1 / ((A : ℂ) + I * ((α * p.1 + β * p.2 : ℝ) : ℂ)) ^ 2) =
      ((2 / (√(A ^ 2 + (α ^ 2 + β ^ 2)) * (A + √(A ^ 2 + (α ^ 2 + β ^ 2)))) : ℝ) : ℂ) := by
  rw [dirAvg_linear (fun r => 1 / ((A : ℂ) + I * (r : ℂ)) ^ 2) h,
    dirAvg_inv_sq_fst hA (Real.sqrt_pos.2 h), Real.sq_sqrt h.le]

end Elementary

end QED.TotalProof.Lbl

end
