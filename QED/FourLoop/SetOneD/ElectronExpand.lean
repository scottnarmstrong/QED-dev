/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronZero
public import QED.FourLoop.SetOneD.ShiftJet
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second derivative at zero external momentum

`expansionStatement` proves `ExpansionStatement`: for a finite sum of integrals of exponentials
times polynomials in the squared external momentum, half the second derivative in the external
momentum at zero is the integral of the derivatives in the squared momentum.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Exponentials times polynomials -/

/-- The derivative of `expCurve`. -/
def expDiff (r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) : ℝ :=
  Real.exp (-(z * r)) * (q 1 + 2 * q 2 * z + 3 * q 3 * z ^ 2 -
    r * (q 0 + q 1 * z + q 2 * z ^ 2 + q 3 * z ^ 3))

theorem expCurve_eq (r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) : expCurve r q z =
    Real.exp (-(z * r)) * (q 0 + q 1 * z + q 2 * z ^ 2 + q 3 * z ^ 3) := by
  simp [expCurve, Fin.sum_univ_four]

theorem expCurve_deriv (r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) :
    HasDerivAt (expCurve r q) (expDiff r q z) z := by
  have e : expCurve r q = fun z => Real.exp (-(z * r)) *
      (q 0 + q 1 * z + q 2 * z ^ 2 + q 3 * z ^ 3) := funext (expCurve_eq r q)
  rw [e]
  have h1 : HasDerivAt (fun z : ℝ => Real.exp (-(z * r))) (Real.exp (-(z * r)) * (-(1 * r))) z :=
    ((hasDerivAt_id z).mul_const r).neg.exp
  have h2 : HasDerivAt (fun z : ℝ => q 0 + q 1 * z + q 2 * z ^ 2 + q 3 * z ^ 3)
      (q 1 * 1 + q 2 * (2 * z) + q 3 * (3 * z ^ 2)) z := by
    have p2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have p3 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
    exact ((((hasDerivAt_id z).const_mul (q 1)).const_add (q 0)).add (p2.const_mul (q 2))).add
      (p3.const_mul (q 3))
  refine (h1.mul h2).congr_deriv ?_
  rw [expDiff]
  ring

theorem expCurve_zero (r : ℝ) (q : Fin 4 → ℝ) : expCurve r q 0 = q 0 := by
  simp [expCurve_eq]

theorem expDiff_zero (r : ℝ) (q : Fin 4 → ℝ) : expDiff r q 0 = expSlope r q := by
  simp [expDiff, expSlope]

theorem expRest_eq (r : ℝ) (q : Fin 4 → ℝ) (z : ℝ) :
    expRest r q z = expCurve r q z - q 0 - z * expSlope r q := by
  rw [expRest, expCurve_eq, expSlope]
  ring

/-- The bound of the integrands for `z ≤ Z`. -/
def expMajor (r : ℝ) (q : Fin 4 → ℝ) (Z : ℝ) : ℝ :=
  3 * (1 + Z) ^ 3 * (∑ k, |q k| + ∑ k, |r * q k|)

theorem exp_bounds {r z Z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (hZ : z ≤ Z) (q : Fin 4 → ℝ) :
    |expCurve r q z| ≤ expMajor r q Z ∧ |expDiff r q z| ≤ expMajor r q Z := by
  have he : Real.exp (-(z * r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz hr))
  have e0 := (Real.exp_pos (-(z * r))).le
  set W := (1 + Z) ^ 3 with hW
  have hZ0 : 0 ≤ Z := hz.trans hZ
  have w0 : 1 ≤ W := one_le_pow₀ (by linarith)
  have w1 : z ≤ W := by nlinarith [pow_nonneg hZ0 2, pow_nonneg hZ0 3]
  have w2 : z ^ 2 ≤ W := by nlinarith [pow_nonneg hZ0 2, pow_nonneg hZ0 3, pow_le_pow_left₀ hz hZ 2]
  have w3 : z ^ 3 ≤ W := by nlinarith [pow_nonneg hZ0 2, pow_nonneg hZ0 3, pow_le_pow_left₀ hz hZ 3]
  have z2 : 0 ≤ z ^ 2 := by positivity
  have z3 : 0 ≤ z ^ 3 := by positivity
  have key (p : Fin 4 → ℝ) : |p 0 + p 1 * z + p 2 * z ^ 2 + p 3 * z ^ 3| ≤ W * ∑ k, |p k| := by
    rw [Fin.sum_univ_four]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg z2, abs_of_nonneg z3]
    nlinarith [mul_le_mul_of_nonneg_left w0 (abs_nonneg (p 0)),
      mul_le_mul_of_nonneg_left w1 (abs_nonneg (p 1)),
      mul_le_mul_of_nonneg_left w2 (abs_nonneg (p 2)),
      mul_le_mul_of_nonneg_left w3 (abs_nonneg (p 3))]
  have s0 : 0 ≤ ∑ k, |q k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have s1 : 0 ≤ ∑ k, |r * q k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have W0 : 0 ≤ W := by linarith
  have cut (x : ℝ) : |Real.exp (-(z * r)) * x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg e0]
    exact mul_le_of_le_one_left (abs_nonneg _) he
  rw [expMajor, ← hW]
  constructor
  · rw [expCurve_eq]
    refine (cut _).trans ((key q).trans ?_)
    nlinarith [mul_nonneg W0 s0, mul_nonneg W0 s1]
  · rw [expDiff]
    refine (cut _).trans ((abs_sub _ _).trans ?_)
    have h1 : |q 1 + 2 * q 2 * z + 3 * q 3 * z ^ 2| ≤ 3 * (W * ∑ k, |q k|) := by
      have := key ![q 1, 2 * q 2, 3 * q 3, 0]
      simp only [Fin.sum_univ_four] at this ⊢
      simp only [Matrix.cons_val, zero_mul, add_zero, abs_zero, abs_mul, Nat.abs_ofNat] at this
      refine this.trans ?_
      nlinarith [mul_nonneg W0 (abs_nonneg (q 0)), mul_nonneg W0 (abs_nonneg (q 1)),
        mul_nonneg W0 (abs_nonneg (q 2))]
    have h2 : |r * (q 0 + q 1 * z + q 2 * z ^ 2 + q 3 * z ^ 3)| ≤ W * ∑ k, |r * q k| := by
      have := key fun k => r * q k
      refine (le_of_eq (congrArg _ ?_)).trans this
      ring
    nlinarith [mul_nonneg W0 s1]

/-! ### The integrals -/

section Integral

variable {A : Type} [MeasurableSpace A] {μ : Measure A} {r : A → ℝ} {q : Fin 4 → A → ℝ}

/-- The integral of `expCurve`. -/
def curveInt (μ : Measure A) (r : A → ℝ) (q : Fin 4 → A → ℝ) (z : ℝ) : ℝ :=
  ∫ α, expCurve (r α) (fun k => q k α) z ∂μ

/-- The integral of the derivatives. -/
def diffInt (μ : Measure A) (r : A → ℝ) (q : Fin 4 → A → ℝ) (z : ℝ) : ℝ :=
  ∫ α, expDiff (r α) (fun k => q k α) z ∂μ

variable (hm : AEStronglyMeasurable r μ) (hr : ∀ᵐ α ∂μ, 0 ≤ r α) (hq : ∀ k, Integrable (q k) μ)
  (hrq : ∀ k, Integrable (fun α => r α * q k α) μ)

include hq hrq in
theorem major_integrable (Z : ℝ) :
    Integrable (fun α => expMajor (r α) (fun k => q k α) Z) μ := by
  unfold expMajor
  exact ((integrable_finsetSum _ fun k _ => (hq k).abs).add
    (integrable_finsetSum _ fun k _ => (hrq k).abs)).const_mul _

include hm hq in
theorem curve_meas (z : ℝ) :
    AEStronglyMeasurable (fun α => expCurve (r α) (fun k => q k α) z) μ ∧
      AEStronglyMeasurable (fun α => expDiff (r α) (fun k => q k α) z) μ := by
  have h (k) := (hq k).aestronglyMeasurable
  have he : AEStronglyMeasurable (fun α => Real.exp (-(z * r α))) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hm.const_mul z).neg
  constructor
  · simp only [expCurve_eq]
    exact he.mul (((((h 0).add ((h 1).mul_const z))).add ((h 2).mul_const _)).add
      ((h 3).mul_const _))
  · unfold expDiff
    exact he.mul ((((h 1).add (((h 2).const_mul 2).mul_const z)).add
      (((h 3).const_mul 3).mul_const _)).sub (hm.mul (((((h 0).add ((h 1).mul_const z))).add
        ((h 2).mul_const _)).add ((h 3).mul_const _))))

include hm hr hq hrq in
theorem curve_integrable {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun α => expCurve (r α) (fun k => q k α) z) μ :=
  (major_integrable hq hrq z).mono' (curve_meas hm hq z).1 (by
    filter_upwards [hr] with α hα using (exp_bounds hα hz le_rfl _).1)

include hm hr hq hrq in
theorem curve_cont : ContinuousWithinAt (curveInt μ r q) (Ici 0) 0 ∧
    ContinuousWithinAt (diffInt μ r q) (Ici 0) 0 := by
  have hs : ∀ᶠ z in 𝓝[Ici 0] (0 : ℝ), 0 ≤ z ∧ z ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with z h1 h2
    exact ⟨h1, h2⟩
  constructor
  · refine continuousWithinAt_of_dominated (bound := fun α => expMajor (r α) (fun k => q k α) 1)
      (Eventually.of_forall fun z => (curve_meas hm hq z).1) ?_ (major_integrable hq hrq 1)
      (ae_of_all _ fun α => ?_)
    · filter_upwards [hs] with z hz
      filter_upwards [hr] with α hα using (exp_bounds hα hz.1 hz.2 _).1
    · exact (expCurve_deriv _ _ 0).continuousAt.continuousWithinAt
  · refine continuousWithinAt_of_dominated (bound := fun α => expMajor (r α) (fun k => q k α) 1)
      (Eventually.of_forall fun z => (curve_meas hm hq z).2) ?_ (major_integrable hq hrq 1)
      (ae_of_all _ fun α => ?_)
    · filter_upwards [hs] with z hz
      filter_upwards [hr] with α hα using (exp_bounds hα hz.1 hz.2 _).2
    · refine Continuous.continuousWithinAt ?_
      unfold expDiff
      fun_prop

include hm hr hq hrq in
/-- The derivative under the integral for `z > 0`. -/
theorem curve_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt (curveInt μ r q) (diffInt μ r q z) z := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo 0 (z + 1))
    (F := fun z α => expCurve (r α) (fun k => q k α) z)
    (F' := fun z α => expDiff (r α) (fun k => q k α) z)
    (bound := fun α => expMajor (r α) (fun k => q k α) (z + 1))
    (Ioo_mem_nhds hz (by linarith)) ?_ (curve_integrable hm hr hq hrq hz.le)
    (curve_meas hm hq z).2 ?_ (major_integrable hq hrq _) ?_).2
  · exact Eventually.of_forall fun z => (curve_meas hm hq z).1
  · filter_upwards [hr] with α hα w hw using (exp_bounds hα hw.1.le hw.2.le _).2
  · exact ae_of_all _ fun α w _ => expCurve_deriv _ _ w

include hq hrq in
theorem slope_integrable : Integrable (fun α => expSlope (r α) (fun k => q k α)) μ :=
  (hq 1).sub (hrq 0)

theorem curveInt_zero : curveInt μ r q 0 = ∫ α, q 0 α ∂μ := by
  simp only [curveInt, expCurve_zero]

theorem diffInt_zero : diffInt μ r q 0 = ∫ α, expSlope (r α) (fun k => q k α) ∂μ := by
  simp only [diffInt, expDiff_zero]

end Integral

/-- **The second derivative at zero external momentum and the rest.** -/
theorem expansionStatement : ExpansionStatement := by
  intro ι A _ _ μ T r q h slope
  let H : ℝ → ℝ := fun z => ∑ i, curveInt μ (r i) (q i) z
  let H' : ℝ → ℝ := fun z => ∑ i, diffInt μ (r i) (q i) z
  have hc (i) := curve_cont (h.meas i) (h.nonneg i) (h.coeff i) (h.slope i)
  have cH : ContinuousWithinAt H (Ici 0) 0 := tendsto_finsetSum _ fun i _ => (hc i).1
  have cH' : ContinuousWithinAt H' (Ici 0) 0 := tendsto_finsetSum _ fun i _ => (hc i).2
  have dH {z : ℝ} (hz : 0 < z) : HasDerivAt H (H' z) z :=
    HasDerivAt.fun_sum fun i _ => curve_deriv (h.meas i) (h.nonneg i) (h.coeff i) (h.slope i) hz
  have H0 : H 0 = ∑ i, ∫ α, q i 0 α ∂μ := by simp only [H, curveInt_zero]
  have H'0 : H' 0 = slope := by simp only [H', diffInt_zero, slope]
  -- the derivative from the right
  have dH0 : HasDerivWithinAt H slope (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun z hz => (dH hz).differentiableAt.differentiableWithinAt)
      (cH.mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
    rw [← H'0]
    refine (cH'.mono Ioi_subset_Ici_self).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (dH hz).deriv.symm
  have sq0 : Tendsto (fun κ : ℝ => κ ^ 2) (𝓝[≠] 0) (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun κ => sq_nonneg κ⟩
    have : Tendsto (fun κ : ℝ => κ ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have T0 : T 0 = H 0 := by
    refine tendsto_nhds_unique (h.cont.tendsto.mono_left nhdsWithin_le_nhds)
      ((cH.tendsto.comp sq0).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with κ hκ using (h.value κ hκ).symm
  have hT : T = fun κ => H (κ ^ 2) := by
    funext κ
    by_cases hκ : κ = 0
    · rw [hκ, T0, zero_pow two_ne_zero]
    · exact h.value κ hκ
  have dT (κ : ℝ) : HasDerivAt T (2 * κ * H' (κ ^ 2)) κ := by
    have hp : HasDerivAt (fun κ : ℝ => κ ^ 2) (2 * κ) κ := by simpa using hasDerivAt_pow 2 κ
    rw [hT]
    by_cases hκ : κ = 0
    · subst hκ
      have h1 : HasDerivWithinAt H slope (Ici 0) ((0 : ℝ) ^ 2) := by
        rwa [zero_pow two_ne_zero]
      have := HasDerivWithinAt.comp_hasDerivAt (h := fun κ : ℝ => κ ^ 2) (0 : ℝ) h1 hp
        (Eventually.of_forall fun κ => sq_nonneg κ)
      refine this.congr_deriv ?_
      ring
    · refine (HasDerivAt.comp (h := fun κ : ℝ => κ ^ 2) κ
        (dH (by positivity : 0 < κ ^ 2)) hp).congr_deriv ?_
      ring
  have ddT : HasDerivAt (fun κ => 2 * κ * H' (κ ^ 2)) (2 * slope) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, ← H'0]
    refine ((cH'.tendsto.comp sq0).const_mul 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ ≠ 0)
    simp only [Function.comp_apply, zero_add, mul_zero, zero_mul, sub_zero, smul_eq_mul]
    field_simp
  have second : iteratedDeriv 2 T 0 / 2 = slope := by
    rw [Jet.second ⟨_, Eventually.of_forall dT, ddT⟩]
    ring
  refine ⟨T0.trans H0, dH0, second, fun κ => ?_⟩
  have iC (i) := curve_integrable (h.meas i) (h.nonneg i) (h.coeff i) (h.slope i) (sq_nonneg κ)
  have iS (i) := slope_integrable (h.coeff i) (h.slope i)
  refine ⟨fun i => ?_, ?_⟩
  · simp only [expRest_eq]
    exact ((iC i).sub (h.coeff i 0)).sub ((iS i).const_mul _)
  · rw [second, T0, H0, hT]
    simp only [expRest_eq, H, slope, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have i1 : Integrable (fun α => expCurve (r i α) (fun k => q i k α) (κ ^ 2) - q i 0 α) μ :=
      (iC i).sub (h.coeff i 0)
    rw [integral_sub i1 ((iS i).const_mul _), integral_sub (iC i) (h.coeff i 0),
      integral_const_mul]
    rfl

end

end QED.FourLoop.QuenchedLoop.Electron
end
