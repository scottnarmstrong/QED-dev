/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickEnergy
public import Mathlib.Algebra.MvPolynomial.PDeriv
import QED.Integration.SpatialIntegralSix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial growth and power-counting estimates for quadratic integrals. -/

public section

open Complex Matrix MeasureTheory Set MvPolynomial Filter
open scoped Real Topology

namespace QED.Integration.LoopWick

private theorem loopWick_continuous_quadratic {ι : Type*} [Fintype ι] (A : Matrix (ι) (ι) ℝ) :
    Continuous (fun x : ι → ℝ => x ⬝ᵥ A *ᵥ x) := by
  simp only [dotProduct, mulVec]
  fun_prop

/-- A positive definite quadratic form dominates the squared norm. -/
theorem loopWick_quadratic_coercive {ι : Type*} [Fintype ι] {A : Matrix (ι) (ι) ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  let S := Metric.sphere (0 : ι → ℝ) 1
  have hn (x : ι → ℝ) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hp (x : ι → ℝ) (hx : x ∈ S) : 0 < x ⬝ᵥ A *ᵥ x := by
    have hx' : x ≠ 0 := by
      intro he
      simp [S, he] at hx
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx'
  obtain ⟨c, hc, h⟩ :=
    (isCompact_sphere (0 : ι → ℝ) 1).exists_forall_le'
      (loopWick_continuous_quadratic A).continuousOn hp
  refine ⟨c, hc, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hxS : ‖x‖⁻¹ • x ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right] using hn x hx
  have hnorm := h _ hxS
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hnorm
  have he : ‖x‖⁻¹ * (‖x‖⁻¹ * (x ⬝ᵥ A *ᵥ x)) =
      (x ⬝ᵥ A *ᵥ x) / ‖x‖ ^ 2 := by ring
  exact (le_div_iff₀ (by positivity)).mp (he ▸ hnorm)

/-- Evaluating a multivariate polynomial at arguments bounded by a common radius. -/
theorem norm_eval_le_loopWick {ι : Type*} (P : MvPolynomial ι ℂ) {f : ι → ℂ}
    {R : ℝ} (hR : 1 ≤ R) (hf : ∀ i, ‖f i‖ ≤ R) :
    ‖eval f P‖ ≤ (∑ e ∈ P.support, ‖P.coeff e‖) * R ^ P.totalDegree := by
  classical
  rw [eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ i ∈ e.support, R ^ e i := Finset.prod_le_prod₀
      (fun i _ => norm_nonneg _) (fun i _ => by rw [norm_pow]; gcongr; exact hf i)
    _ = R ^ (e.sum fun _ a => a) := by rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := pow_le_pow_right₀ hR (le_totalDegree he)

private theorem loopWick_norm_shift_cpow_le {w s : ℂ} (hw : w ∈ slitPlane) (hs : 0 ≤ s.re) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℝ, 0 ≤ q →
      ‖((q : ℂ) + w) ^ (-s)‖ ≤ B * (1 + q) ^ (-s.re) := by
  obtain ⟨k, hk, hbound⟩ := QED.Integration.Spatial.exists_lower_bound_ofReal_add hw
  refine ⟨k ^ (-s.re) * Real.exp (π * |s.im|), by positivity, fun q hq => ?_⟩
  have hp : 0 < k * (1 + q) := by positivity
  have hz := QED.Integration.Spatial.ofReal_add_ne_zero hw hq
  have he : (((q : ℂ) + w).arg * s.im) ≤ π * |s.im| := by
    calc
      _ ≤ |((q : ℂ) + w).arg * s.im| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
  rw [norm_cpow_of_ne_zero hz, neg_re, neg_im, mul_neg, Real.exp_neg, div_inv_eq_mul]
  have hr := Real.rpow_le_rpow_of_nonpos hp (hbound q hq) (neg_nonpos.mpr hs)
  rw [Real.mul_rpow hk.le (by positivity)] at hr
  calc
    _ ≤ (k ^ (-s.re) * (1 + q) ^ (-s.re)) * Real.exp (π * |s.im|) := by gcongr
    _ = _ := by ring

/-- A numerator of polynomial growth times the shifted quadratic kernel is bounded by the
same radial weight with its exponent decreased by half the degree. -/
theorem loopWick_growth_mul_quadratic_cpow {ι : Type*} [Fintype ι] {d : ℕ} {A : Matrix (ι) (ι) ℝ}
    (hA : A.PosDef) {w s : ℂ} (hw : w ∈ slitPlane) (hs : 0 ≤ s.re)
    {f : (ι → ℝ) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ M * (max 1 ‖x‖) ^ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ι → ℝ,
      ‖f x * (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-s)‖ ≤
        K * (1 + x ⬝ᵥ A *ᵥ x) ^ ((d : ℝ) / 2 - s.re) := by
  obtain ⟨c, hc, hco⟩ := loopWick_quadratic_coercive hA
  obtain ⟨B, hB, hker⟩ := loopWick_norm_shift_cpow_le hw hs
  let C := 1 + c⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨M * C ^ ((d : ℝ) / 2) * B, by positivity, fun x => ?_⟩
  let q := x ⬝ᵥ A *ᵥ x
  have hq : 0 ≤ q := (by positivity : 0 ≤ c * ‖x‖ ^ 2).trans (hco x)
  have hcq : ‖x‖ ^ 2 ≤ c⁻¹ * q := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    simpa only [mul_comm] using hco x
  have ht : 0 < 1 + q := by positivity
  have hn : max 1 ‖x‖ ≤ Real.sqrt (C * (1 + q)) := by
    rw [max_le_iff]
    constructor
    · apply Real.le_sqrt_of_sq_le
      have hC1 : 1 ≤ C := le_add_of_nonneg_right (by positivity)
      simpa only [one_pow, one_mul] using mul_le_mul hC1
        (show 1 ≤ 1 + q by linarith) zero_le_one hC.le
    · apply Real.le_sqrt_of_sq_le
      have hh : 0 ≤ c⁻¹ := by positivity
      dsimp [C]
      linarith
  have hp : (max 1 ‖x‖) ^ d ≤ C ^ ((d : ℝ) / 2) * (1 + q) ^ ((d : ℝ) / 2) := by
    refine (pow_le_pow_left₀ (by positivity) hn d).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * d = d / 2 by ring, Real.mul_rpow hC.le ht.le]
  change ‖f x * ((q : ℂ) + w) ^ (-s)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ (M * (C ^ ((d : ℝ) / 2) * (1 + q) ^ ((d : ℝ) / 2))) *
        (B * (1 + q) ^ (-s.re)) :=
      mul_le_mul ((hf x).trans (mul_le_mul_of_nonneg_left hp hM)) (hker q hq)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      change _ = _ * (1 + q) ^ _
      rw [sub_eq_add_neg, Real.rpow_add ht]
      ring

private theorem integrable_quadratic_cpow_of_fintype_loopWick {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {w s : ℂ} (hw : w ∈ slitPlane)
    (hs : ((Fintype.card ι : ℕ) : ℝ) / 2 < s.re) :
    Integrable (fun x : ι → ℝ => (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-s)) := by
  let p := (Fintype.equivFin ι).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) p
  have he : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ p
  have hq (x : Fin (Fintype.card ι) → ℝ) :
      e x ⬝ᵥ A *ᵥ e x = x ⬝ᵥ (A.submatrix p p) *ᵥ x := by
    have heq (i : Fin (Fintype.card ι)) : e x (p i) = x i :=
      MeasurableEquiv.piCongrLeft_apply_apply p (β := fun _ => ℝ) x i
    symm
    simp only [dotProduct, mulVec, submatrix_apply]
    refine Fintype.sum_equiv p _ _ fun i => ?_
    rw [heq]
    congr 1
    exact Fintype.sum_equiv p _ _ fun j => by rw [heq]
  rw [← he.integrable_comp_emb e.measurableEmbedding]
  change Integrable (fun x => (((e x ⬝ᵥ A *ᵥ e x : ℝ) : ℂ) + w) ^ (-s))
  simp_rw [hq]
  exact integrable_dotProduct_mulVec_add_cpow_loopWick (hA.submatrix p.injective) hw hs

/-- Absolute convergence under the degree and dimension bound for a numerator of polynomial
growth. -/
theorem integrable_growth_mul_quadratic_cpow_loopWick {ι : Type*} [Fintype ι] {d : ℕ}
    {A : Matrix (ι) (ι) ℝ} (hA : A.PosDef) {w s : ℂ} (hw : w ∈ slitPlane)
    (hs : ((d : ℝ) + Fintype.card ι) / 2 < s.re) {f : (ι → ℝ) → ℂ} (hcont : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M * (max 1 ‖x‖) ^ d) :
    Integrable (fun x : ι → ℝ => f x * (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-s)) := by
  have hs0 : 0 ≤ s.re := by
    have hp : 0 ≤ ((d : ℝ) + Fintype.card ι) / 2 := by positivity
    linarith
  obtain ⟨K, _, hK⟩ := loopWick_growth_mul_quadratic_cpow hA hw hs0 hM hf
  let p := s.re - (d : ℝ) / 2
  have hp : ((Fintype.card ι : ℕ) : ℝ) / 2 < (p : ℂ).re := by
    change ((Fintype.card ι : ℕ) : ℝ) / 2 < s.re - (d : ℝ) / 2
    linarith
  have hnorm := (integrable_quadratic_cpow_of_fintype_loopWick hA one_mem_slitPlane hp).norm
  have hi := hnorm.const_mul K
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine (hcont.mul (continuous_iff_continuousAt.mpr fun x => ?_)).aestronglyMeasurable
    have hq : 0 ≤ x ⬝ᵥ A *ᵥ x := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
    have hz : ((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w ∈ slitPlane := by
      rw [mem_slitPlane_iff, add_re, ofReal_re, add_im, ofReal_im, zero_add]
      exact (mem_slitPlane_iff.mp hw).imp (fun h => by linarith) id
    exact (continuousAt_cpow_const hz).comp (f := fun y : ι → ℝ =>
      ((y ⬝ᵥ A *ᵥ y : ℝ) : ℂ) + w)
      ((continuous_ofReal.comp (loopWick_continuous_quadratic A)).continuousAt.add
        continuousAt_const)
  · have hq : 0 ≤ x ⬝ᵥ A *ᵥ x := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
    convert hK x using 1
    rw [← ofReal_one, ← ofReal_add, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, ofReal_re]
    rw [add_comm (x ⬝ᵥ A *ᵥ x) 1, show -p = (d : ℝ) / 2 - s.re by dsimp [p]; ring]

/-- If the radial exponent is negative, the product tends to zero at either end of a
nonconstant line. -/
theorem tendsto_growth_mul_quadratic_cpow_of_abs_loopWick {ι : Type*} [Fintype ι] {d : ℕ}
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {w s : ℂ} (hw : w ∈ slitPlane) (hs : (d : ℝ) / 2 < s.re)
    {f : (ι → ℝ) → ℂ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M * (max 1 ‖x‖) ^ d)
    (x : ι → ℝ) {v : ι → ℝ} (hv : v ≠ 0) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => f (x + t • v) *
      ((((x + t • v) ⬝ᵥ A *ᵥ (x + t • v) : ℝ) : ℂ) + w) ^ (-s)) l (𝓝 0) := by
  have hs0 : 0 ≤ s.re := (show 0 ≤ (d : ℝ) / 2 by positivity).trans hs.le
  obtain ⟨K, _, hK⟩ := loopWick_growth_mul_quadratic_cpow hA hw hs0 hM hf
  obtain ⟨c, hc, hco⟩ := loopWick_quadratic_coercive hA
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm : Tendsto (fun t : ℝ => ‖x + t • v‖) l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hl.eventually_ge_atTop ((b + ‖x‖) / ‖v‖)] with t ht
    have hh := norm_sub_le (x + t • v) x
    rw [show x + t • v - x = t • v by abel, norm_smul, Real.norm_eq_abs] at hh
    have hmul := (div_le_iff₀ hvn).mp ht
    linarith
  have hq : Tendsto (fun t : ℝ => 1 + (x + t • v) ⬝ᵥ A *ᵥ (x + t • v)) l atTop :=
    tendsto_atTop_mono (fun t => (hco (x + t • v)).trans (le_add_of_nonneg_left zero_le_one))
      (((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hnorm).const_mul_atTop hc)
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp hq
  have hm := hlim.const_mul K
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun t => norm_nonneg _) (fun t => hK (x + t • v))
  simpa only [Function.comp_apply, mul_zero, neg_sub] using hm

end QED.Integration.LoopWick
