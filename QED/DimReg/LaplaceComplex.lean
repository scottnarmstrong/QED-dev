/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
public import QED.DimReg.InsSmooth
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Laplace integrals with complex exponents

The functions `D h` have complex values.

* `clap D y x`: the exponential function of `-∑ h, y h * D h x`;
* `clap_insPow`, `clap_insPoly`: an integral of it can be differentiated in the parameters `y`
  under the integral, if the functions `D h` are bounded by `ρ` and each power of `ρ` times
  the exponential function is integrable;
* `integral_wtAll`: the inverse of a product of powers of numbers with positive real part, as an
  integral over parameters;
* `clap_fubini`: the integral over the parameters and the other integral exchanged. Absolute
  convergence is needed with the real parts of the denominators.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.DimReg.DilVal (orth mem_orth measurableSet_orth)

namespace QED.DimReg

/-! ### Derivatives under the integral -/

section Laplace

variable {X : Type*} {K : ℕ} {D : Fin K → X → ℂ} {ρ : X → ℝ} {P : Set (Fin K → ℝ)}

/-- The exponential function of the linear combination with the coefficients `y`. -/
noncomputable def clap (D : Fin K → X → ℂ) (y : Fin K → ℝ) (x : X) : ℂ :=
  Complex.exp (-∑ h, (y h : ℂ) * D h x)

theorem clap_update (y : Fin K → ℝ) (i : Fin K) (r : ℝ) (x : X) :
    clap D (Function.update y i r) x =
      clap D y x * Complex.exp (-(((r : ℂ) - y i) * D i x)) := by
  have h : ∑ h, (Function.update y i r h : ℂ) * D h x =
      ∑ h, (y h : ℂ) * D h x + ((r : ℂ) - y i) * D i x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun h => (y h : ℂ) * D h x) (Finset.mem_univ i),
      Function.update_self,
      Finset.sum_congr rfl fun h hh => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)]]
    ring
  rw [clap, clap, h, neg_add, Complex.exp_add]

theorem norm_clap_update (y : Fin K → ℝ) (i : Fin K) (r : ℝ) (x : X) :
    ‖clap D (Function.update y i r) x‖ =
      ‖clap D y x‖ * Real.exp (-((r - y i) * (D i x).re)) := by
  rw [clap_update, norm_mul, Complex.norm_exp]
  simp

/-- Between two parameters the exponential function is at most the sum of the values there. -/
theorem norm_clap_update_le (y : Fin K → ℝ) (i : Fin K) {δ r : ℝ} (hr : |r - y i| ≤ δ) (x : X) :
    ‖clap D (Function.update y i r) x‖ ≤ ‖clap D (Function.update y i (y i - δ)) x‖ +
      ‖clap D (Function.update y i (y i + δ)) x‖ := by
  simp only [norm_clap_update, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  rcases le_total 0 (D i x).re with h | h
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    nlinarith
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
    nlinarith

/-- An open set contains the changes of one coordinate by a small number. -/
theorem exists_update_mem (hP : IsOpen P) {y : Fin K → ℝ} (hy : y ∈ P) (i : Fin K) :
    ∃ δ > 0, ∀ r, |r - y i| ≤ δ → Function.update y i r ∈ P := by
  have h : Tendsto (Function.update y i) (𝓝 (y i)) (𝓝 y) := by
    simpa using (continuous_const.update i continuous_id :
      Continuous (Function.update y i)).tendsto (y i)
  obtain ⟨ε, h1, h2⟩ := Metric.eventually_nhds_iff.1 (h.eventually (hP.mem_nhds hy))
  exact ⟨ε / 2, by positivity, fun r hr => h2 (by rw [Real.dist_eq]; linarith)⟩

theorem norm_prod_pow_le (hρ : ∀ h x, ‖D h x‖ ≤ ρ x) (k : Fin K → ℕ) (x : X) :
    ‖∏ h, D h x ^ k h‖ ≤ ρ x ^ ∑ h, k h := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun h _ => norm_nonneg _) fun h _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hρ h x) _

variable [MeasurableSpace X] {μ : Measure X}

theorem aestronglyMeasurable_clap (hD : ∀ h, AEStronglyMeasurable (D h) μ) (y : Fin K → ℝ) :
    AEStronglyMeasurable (clap D y) μ :=
  Complex.continuous_exp.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum _ fun h _ => (hD h).const_mul _).neg

/-- **The factor `D i`** comes from the derivative in the parameter `i`. -/
theorem clap_step (hP : IsOpen P) (hD : ∀ h, AEStronglyMeasurable (D h) μ)
    (hρ : ∀ h x, ‖D h x‖ ≤ ρ x)
    (hw : ∀ y ∈ P, ∀ m : ℕ, Integrable (fun x => ρ x ^ m * ‖clap D y x‖) μ) {M : X → ℂ}
    (hM : AEStronglyMeasurable M μ) {m : ℕ} (hm : ∀ x, ‖M x‖ ≤ ρ x ^ m) (i : Fin K)
    {y : Fin K → ℝ} (hy : y ∈ P) :
    HasDerivAt (fun r => ∫ x, M x * clap D (Function.update y i r) x ∂μ)
      (-∫ x, M x * D i x * clap D y x ∂μ) (y i) := by
  obtain ⟨δ, hδ, h⟩ := exists_update_mem hP hy i
  have h2 : |δ| ≤ δ := (abs_of_pos hδ).le
  have hρ0 (x : X) : 0 ≤ ρ x := (norm_nonneg _).trans (hρ i x)
  have hi := (hw _ (h (y i - δ) (by simpa using h2)) (m + 1)).add
    (hw _ (h (y i + δ) (by simpa using h2)) (m + 1))
  have hb (r : ℝ) (hr : |r - y i| ≤ δ) (x : X) :
      ‖M x * D i x * clap D (Function.update y i r) x‖ ≤
        ρ x ^ (m + 1) * ‖clap D (Function.update y i (y i - δ)) x‖ +
          ρ x ^ (m + 1) * ‖clap D (Function.update y i (y i + δ)) x‖ := by
    rw [norm_mul, norm_mul, ← mul_add, pow_succ]
    exact mul_le_mul (mul_le_mul (hm x) (hρ i x) (norm_nonneg _) (pow_nonneg (hρ0 x) _))
      (norm_clap_update_le y i hr x) (norm_nonneg _) (by have := hρ0 x; positivity)
  have hmeas (y : Fin K → ℝ) := aestronglyMeasurable_clap hD y
  have hint : Integrable (fun x => M x * clap D y x) μ :=
    (hw y hy m).mono' (hM.mul (hmeas y)) (.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _))
  have h4 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := y i)
    (F := fun r x => M x * clap D (Function.update y i r) x)
    (F' := fun r x => -(M x * D i x * clap D (Function.update y i r) x))
    (Metric.ball_mem_nhds (y i) hδ) (.of_forall fun r => hM.mul (hmeas _))
    (by simpa using hint)
    (by
      simp only [Function.update_eq_self]
      exact ((hM.mul (hD i)).mul (hmeas y)).neg)
    (.of_forall fun x r hr => by
      rw [norm_neg]
      exact hb r (by rw [Metric.mem_ball, Real.dist_eq] at hr; exact hr.le) x) hi
    (.of_forall fun x r _ => by
      simp only [clap_update]
      have h5 : HasDerivAt (fun r : ℝ => -(((r : ℂ) - y i) * D i x)) (-D i x) r := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := r)).sub_const (y i : ℂ)).mul_const
          (D i x)).fun_neg
      refine ((h5.cexp.const_mul (clap D y x)).const_mul (M x)).congr_deriv ?_
      ring)
  simpa only [integral_neg, Function.update_eq_self] using h4.2

theorem clap_integrable (hD : ∀ h, AEStronglyMeasurable (D h) μ) (hρ : ∀ h x, ‖D h x‖ ≤ ρ x)
    {y : Fin K → ℝ} (hw : ∀ m : ℕ, Integrable (fun x => ρ x ^ m * ‖clap D y x‖) μ)
    (k : Fin K → ℕ) : Integrable (fun x => (∏ h, D h x ^ k h) * clap D y x) μ :=
  (hw (∑ h, k h)).mono' ((Finset.aestronglyMeasurable_fun_prod _ fun h _ => (hD h).pow _).mul
    (aestronglyMeasurable_clap hD y)) (.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_prod_pow_le hρ k x) (norm_nonneg _))

/-- **The iterated derivatives of an integral of exponential functions.** -/
theorem clap_insPow (hP : IsOpen P) (hD : ∀ h, AEStronglyMeasurable (D h) μ)
    (hρ : ∀ h x, ‖D h x‖ ≤ ρ x)
    (hw : ∀ y ∈ P, ∀ m : ℕ, Integrable (fun x => ρ x ^ m * ‖clap D y x‖) μ) (k : Fin K → ℕ) :
    ∀ y ∈ P, F3cJet.insPow k (fun y => ∫ x, clap D y x ∂μ) y =
      ∫ x, (∏ h, D h x ^ k h) * clap D y x ∂μ := by
  refine F3cJet.insPow_induction (ι := Unit) (f := fun _ y => ∫ x, clap D y x ∂μ)
    (p := fun m f => ∀ y ∈ P, f () y = ∫ x, (∏ h, D h x ^ m h) * clap D y x ∂μ)
    (fun m i f hf y hy => ?_) (fun y hy => by simp) k
  have e (x : X) : ∏ h, D h x ^ (m + Pi.single i 1 : Fin K → ℕ) h =
      (∏ h, D h x ^ m h) * D i x := by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun h _ hh => by simp [hh]) (by simp)]
    simp
  have h2 := clap_step hP hD hρ hw (M := fun x => ∏ h, D h x ^ m h)
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun h _ => (hD h).pow (m h))
    (norm_prod_pow_le hρ m) i hy
  obtain ⟨δ, hδ, h⟩ := exists_update_mem hP hy i
  have h3 : (fun r => f () (Function.update y i r)) =ᶠ[𝓝 (y i)] fun r =>
      ∫ x, (∏ h, D h x ^ m h) * clap D (Function.update y i r) x ∂μ := by
    filter_upwards [Metric.ball_mem_nhds (y i) hδ] with r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    exact hf _ (h r hr.le)
  change -deriv (fun r => f () (Function.update y i r)) (y i) = _
  simp only [h3.deriv_eq, h2.deriv, neg_neg, e]

/-- **A polynomial in the functions `D h`** as a polynomial in the derivatives. -/
theorem clap_insPoly (hP : IsOpen P) (hD : ∀ h, AEStronglyMeasurable (D h) μ)
    (hρ : ∀ h x, ‖D h x‖ ≤ ρ x)
    (hw : ∀ y ∈ P, ∀ m : ℕ, Integrable (fun x => ρ x ^ m * ‖clap D y x‖) μ)
    (q : MvPolynomial (Fin K) ℝ) {y : Fin K → ℝ} (hy : y ∈ P) :
    F3cJet.insPoly (fun y => ∫ x, clap D y x ∂μ) y q =
      ∫ x, q.aeval (fun h => D h x) * clap D y x ∂μ := by
  have e (x : X) : q.aeval (fun h => D h x) * clap D y x =
      ∑ α ∈ q.support, (q.coeff α : ℂ) * ((∏ h, D h x ^ α h) * clap D y x) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by simp [mul_assoc]
  simp only [e]
  rw [integral_finsetSum _ fun α _ => (clap_integrable hD hρ (hw y hy) _).const_mul _,
    F3cJet.insPoly_apply]
  exact Finset.sum_congr rfl fun α _ => by
    rw [clap_insPow hP hD hρ hw _ y hy, integral_const_mul]

end Laplace

/-! ### The parameters -/

theorem integrableOn_pow_mul_cexp (k : ℕ) {b : ℂ} (hb : 0 < b.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (-(t * b))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := k) (b := b.re)
    (by have := k.cast_nonneg (α := ℝ); linarith) one_pos hb
  refine Integrable.mono' h (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have ht' : (0 : ℝ) < t := ht
  simp [Complex.norm_exp, abs_of_pos ht', mul_comm]

theorem integral_pow_mul_cexp {b : ℂ} (hb : 0 < b.re) : ∀ k : ℕ,
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * Complex.exp (-(t * b)) = k.factorial * (b ^ (k + 1))⁻¹
  | 0 => by
    have h := integral_exp_mul_complex_Ioi (a := -b) (by simpa using hb) 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [← neg_neg b⁻¹, ← inv_neg]
    simpa [mul_comm, neg_div] using h
  | k + 1 => by
    have hb0 : b ≠ 0 := fun h => by simp [h] at hb
    have ht : Tendsto (fun t : ℝ => (t : ℂ) ^ (k + 1) * Complex.exp (-(t * b))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 1 : ℕ) : ℝ) b.re hb)
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Real.rpow_natCast]
      simp [Complex.norm_exp, abs_of_pos ht, mul_comm]
    have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1) * Complex.exp (-(t * b)))
        ((k + 1 : ℕ) * ((t : ℂ) ^ k * Complex.exp (-(t * b))) -
          b * ((t : ℂ) ^ (k + 1) * Complex.exp (-(t * b)))) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      exact ((h1.pow (k + 1)).mul (h1.mul_const b).neg.cexp).congr_deriv (by
        simp only [Pi.pow_apply, Pi.neg_apply, Nat.add_sub_cancel]; ring)
    have h1 := (integrableOn_pow_mul_cexp k hb).const_mul ((k + 1 : ℕ) : ℂ)
    have h2 := (integrableOn_pow_mul_cexp (k + 1) hb).const_mul b
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hder t) (h1.sub h2) ht
    rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_pow_mul_cexp hb k] at h
    simp only [Complex.ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_mul, sub_zero] at h
    refine mul_left_cancel₀ hb0 ((sub_eq_zero.1 h).symm.trans ?_)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

variable {N : ℕ} {p : Fin N → ℕ}

/-- The weight of the parameters for the powers `p` of the denominators. -/
noncomputable def wtAll (p : Fin N → ℕ) (s : Fin N → ℝ) : ℝ :=
  ∏ i, ((p i - 1).factorial : ℝ)⁻¹ * s i ^ (p i - 1)

theorem wtAll_nonneg (p : Fin N → ℕ) {s : Fin N → ℝ} (hs : s ∈ orth (Fin N)) : 0 ≤ wtAll p s :=
  Finset.prod_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg (mem_orth.1 hs i).le _)

theorem measurable_wtAll (p : Fin N → ℕ) : Measurable (wtAll p) := by
  unfold wtAll
  fun_prop

/-- **The inverse of a product of powers** as an integral over parameters. -/
theorem integral_wtAll (h1 : ∀ i, 1 ≤ p i) {b : Fin N → ℂ} (hb : ∀ i, 0 < (b i).re) :
    IntegrableOn (fun s => (wtAll p s : ℂ) * Complex.exp (-∑ i, (s i : ℂ) * b i))
        (orth (Fin N)) ∧
      ∫ s in orth (Fin N), (wtAll p s : ℂ) * Complex.exp (-∑ i, (s i : ℂ) * b i) =
        (∏ i, b i ^ p i)⁻¹ := by
  have e (s : Fin N → ℝ) : (wtAll p s : ℂ) * Complex.exp (-∑ i, (s i : ℂ) * b i) =
      ∏ i, (((p i - 1).factorial : ℂ)⁻¹ *
        ((s i : ℂ) ^ (p i - 1) * Complex.exp (-(s i * b i)))) := by
    rw [wtAll, ← Finset.sum_neg_distrib, Complex.exp_sum, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by push_cast; ring
  simp only [e, IntegrableOn]
  rw [orth, volume_pi, Measure.restrict_pi_pi]
  refine ⟨Integrable.fintype_prod (f := fun i (t : ℝ) => ((p i - 1).factorial : ℂ)⁻¹ *
    ((t : ℂ) ^ (p i - 1) * Complex.exp (-(t * b i)))) fun i =>
      (integrableOn_pow_mul_cexp _ (hb i)).const_mul _, ?_⟩
  rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) => ((p i - 1).factorial : ℂ)⁻¹ *
    ((t : ℂ) ^ (p i - 1) * Complex.exp (-(t * b i)))), ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_pow_mul_cexp (hb i), Nat.sub_add_cancel (h1 i),
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]

/-- **The integrals exchanged.** If the integral with the powers of the real parts of the
denominators converges absolutely, then the integral with the powers of the denominators is the
integral over the parameters of the integrals with the exponential function, and this integral
converges absolutely too. -/
theorem clap_fubini {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {D : Fin N → X → ℂ} {w : X → ℂ} (hD : ∀ h, Measurable (D h)) (hw : AEStronglyMeasurable w μ)
    (hpos : ∀ᵐ x ∂μ, ∀ i, 0 < (D i x).re) (h1 : ∀ i, 1 ≤ p i)
    (hi : Integrable (fun x => ‖w x‖ / ∏ i, (D i x).re ^ p i) μ) :
    IntegrableOn (fun s => (wtAll p s : ℂ) * ∫ x, w x * clap D s x ∂μ) (orth (Fin N)) ∧
      ∫ s in orth (Fin N), (wtAll p s : ℂ) * ∫ x, w x * clap D s x ∂μ =
        ∫ x, w x / ∏ i, D i x ^ p i ∂μ := by
  let f : X × (Fin N → ℝ) → ℂ := fun z => w z.1 * ((wtAll p z.2 : ℂ) * clap D z.2 z.1)
  have hm : AEStronglyMeasurable f (μ.prod (volume.restrict (orth (Fin N)))) := by
    refine hw.comp_fst.mul (Measurable.aestronglyMeasurable ?_)
    refine (Complex.measurable_ofReal.comp ((measurable_wtAll p).comp measurable_snd)).mul
      (Complex.measurable_exp.comp (Measurable.neg ?_))
    exact Finset.measurable_sum _ fun i _ => (Complex.measurable_ofReal.comp
      ((measurable_pi_apply i).comp measurable_snd)).mul ((hD i).comp measurable_fst)
  have hn (x : X) (hx : ∀ i, 0 < (D i x).re) :
      ∫ s in orth (Fin N), ‖f (x, s)‖ = ‖w x‖ / ∏ i, (D i x).re ^ p i := by
    have e : ∀ s ∈ orth (Fin N), ‖f (x, s)‖ =
        ‖w x‖ * ((wtAll p s : ℂ) * Complex.exp (-∑ i, (s i : ℂ) * ((D i x).re : ℂ))).re :=
      fun s hs => by
        have e1 : (wtAll p s : ℂ) * Complex.exp (-∑ i, (s i : ℂ) * ((D i x).re : ℂ)) =
            ((wtAll p s * Real.exp (-∑ i, s i * (D i x).re) : ℝ) : ℂ) := by push_cast; rfl
        rw [e1, Complex.ofReal_re, norm_mul, norm_mul, clap, Complex.norm_exp,
          Complex.norm_real, Real.norm_of_nonneg (wtAll_nonneg p hs)]
        simp
    obtain ⟨h2, h3⟩ := integral_wtAll (p := p) (b := fun i => ((D i x).re : ℂ)) h1
      (by simpa using hx)
    have h4 : ∫ s in orth (Fin N), ((wtAll p s : ℂ) *
        Complex.exp (-∑ i, (s i : ℂ) * ((D i x).re : ℂ))).re =
          (∫ s in orth (Fin N), (wtAll p s : ℂ) *
            Complex.exp (-∑ i, (s i : ℂ) * ((D i x).re : ℂ))).re := integral_re h2
    rw [setIntegral_congr_fun measurableSet_orth e, integral_const_mul, h4, h3, div_eq_mul_inv]
    norm_cast
  have hf : Integrable f (μ.prod (volume.restrict (orth (Fin N)))) := by
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · filter_upwards [hpos] with x hx
      exact (integral_wtAll (b := fun i => D i x) h1 hx).1.const_mul (w x)
    · refine hi.congr ?_
      filter_upwards [hpos] with x hx
      exact (hn x hx).symm
  have e (s : Fin N → ℝ) : ∫ x, f (x, s) ∂μ =
      (wtAll p s : ℂ) * ∫ x, w x * clap D s x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [f]
    ring
  have h2 := hf.integral_prod_right
  have h3 := integral_integral_swap (f := fun x s => f (x, s)) hf
  simp only [e] at h2 h3
  refine ⟨h2, h3.symm.trans (integral_congr_ae ?_)⟩
  filter_upwards [hpos] with x hx
  simp only [f]
  rw [integral_const_mul, div_eq_mul_inv]
  exact congrArg _ (integral_wtAll (b := fun i => D i x) h1 hx).2

end QED.DimReg

end
