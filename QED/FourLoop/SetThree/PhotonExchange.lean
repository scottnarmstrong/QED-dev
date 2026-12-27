/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.PhotonWeight
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Schwinger parameters with arbitrary photon weights, and the exchange of the integrals

The version of `QED.ChainProof.SetEThree.integral_schwinger_swap` with one weight for each photon.

* `PhotonWeight.integrable`, `PhotonWeight.norm_integral_le`: the integral of `photonOf w z` over
  the Schwinger parameter converges absolutely for `Re z > -c`, and the integral of the absolute
  value is at most a multiple of `1 / (Re z + c)²`.
* `photonOf_pair`: the photon function of a pair of masses is the regulated propagator.
* `integrable_schwinger_weight`: the function of `x` and of the Schwinger parameters is integrable
  on the product space. The only assumption on the integrals is the integrability in `x` of the
  numerator with a double pole `1 / (D + c)²` for each photon.
* `integral_schwinger_weight`: the exchange of the integrals over `x` and over the parameters.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ThreeLoopE (ctReg)

namespace QED.FourLoop.SetThree

/-! ### One parameter -/

private theorem fub_integrable (k : ℕ) {d : ℂ} (hd : 0 < d.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * exp (-(t * d))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := k) (b := d.re)
    (by have := k.cast_nonneg (α := ℝ); linarith) one_pos hd
  refine Integrable.mono' h (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have ht' : (0 : ℝ) < t := ht
  simp [norm_exp, abs_of_pos ht', mul_comm]

private theorem fub_tendsto (k : ℕ) {d : ℂ} (hd : 0 < d.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ k * exp (-(t * d))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) d.re hd)
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [norm_exp, abs_of_pos ht, mul_comm]

private theorem fub_integral {d : ℂ} (hd : 0 < d.re) : ∀ k : ℕ,
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * exp (-(t * d)) = k.factorial * (d ^ (k + 1))⁻¹
  | 0 => by
    have h := integral_exp_mul_complex_Ioi (a := -d) (by simpa using hd) 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [← neg_neg d⁻¹, ← inv_neg]
    simpa [mul_comm, neg_div] using h
  | k + 1 => by
    have hd0 : d ≠ 0 := fun h => by simp [h] at hd
    have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1) * exp (-(t * d)))
        ((k + 1 : ℕ) * ((t : ℂ) ^ k * exp (-(t * d))) -
          d * ((t : ℂ) ^ (k + 1) * exp (-(t * d)))) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := ofRealCLM.hasDerivAt
      exact ((h1.pow (k + 1)).mul (h1.mul_const d).neg.cexp).congr_deriv (by
        simp only [Pi.pow_apply, Pi.neg_apply, Nat.add_sub_cancel]; ring)
    have h1 := (fub_integrable k hd).const_mul ((k + 1 : ℕ) : ℂ)
    have h2 := (fub_integrable (k + 1) hd).const_mul d
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hder t) (h1.sub h2)
      (fub_tendsto (k + 1) hd)
    rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, fub_integral hd k] at h
    simp only [ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_mul, sub_zero] at h
    refine mul_left_cancel₀ hd0 ((sub_eq_zero.1 h).symm.trans ?_)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The integral of the absolute value of a power times an exponential. -/
private theorem fub_norm {d : ℂ} (hd : 0 < d.re) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(t * d.re)) = k.factorial * (d.re ^ (k + 1))⁻¹ := by
  have h := fub_integral (d := (d.re : ℂ)) (by simpa using hd) k
  have e : ∀ t : ℝ, (t : ℂ) ^ k * exp (-(t * (d.re : ℂ))) =
      ((t ^ k * Real.exp (-(t * d.re)) : ℝ) : ℂ) := fun t => by push_cast; rfl
  simp only [e] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

private theorem fub_norm_integrable {d : ℂ} (hd : 0 < d.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(t * d.re))) (Ioi 0) := by
  refine (fub_integrable k hd).norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  have ht' : (0 : ℝ) < t := ht
  simp [norm_exp, abs_of_pos ht']

section One

variable {c : ℝ} {w : ℝ → ℝ} {z : ℂ}

theorem PhotonWeight.aestronglyMeasurable (h : PhotonWeight c w) :
    AEStronglyMeasurable w (volume.restrict (Ioi 0)) :=
  h.meas.aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ha => indicator_of_mem ha w)

/-- The integrand of `photonOf` is bounded by an integrable function. -/
theorem PhotonWeight.norm_le {C : ℝ} (hC : ∀ a, 0 < a → |w a| ≤ C * (a * Real.exp (-(c * a))))
    {a : ℝ} (ha : 0 < a) : ‖(w a : ℂ) * exp (-(a * z))‖ ≤
      C * (a ^ 1 * Real.exp (-(a * (z + c).re))) := by
  have e : ‖exp (-(a * z))‖ = Real.exp (-(a * z.re)) := by simp [norm_exp]
  rw [norm_mul, norm_real, Real.norm_eq_abs, e]
  refine (mul_le_mul_of_nonneg_right (hC a ha) (Real.exp_pos _).le).trans_eq ?_
  rw [add_re, ofReal_re, mul_add, neg_add, Real.exp_add, pow_one, mul_comm c a]
  ring

/-- **The integral over the Schwinger parameter** converges for `Re z > -c`. -/
theorem PhotonWeight.integrable (h : PhotonWeight c w) (hz : 0 < (z + c).re) :
    IntegrableOn (fun a : ℝ => (w a : ℂ) * exp (-(a * z))) (Ioi 0) := by
  obtain ⟨C, hC⟩ := h.bound
  refine ((fub_norm_integrable hz 1).const_mul C).mono'
    ((continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable).mul (by fun_prop))
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha => PhotonWeight.norm_le hC ha)

/-- The integral of the absolute value decays like a double pole. -/
theorem PhotonWeight.norm_integral_le {C : ℝ}
    (h : PhotonWeight c w) (hC : ∀ a, 0 < a → |w a| ≤ C * (a * Real.exp (-(c * a))))
    (hz : 0 < (z + c).re) :
    ∫ a in Ioi (0 : ℝ), ‖(w a : ℂ) * exp (-(a * z))‖ ≤ C * ((z + c).re ^ 2)⁻¹ := by
  refine (setIntegral_mono_on (h.integrable hz).norm ((fub_norm_integrable hz 1).const_mul C)
    measurableSet_Ioi fun a ha => PhotonWeight.norm_le hC ha).trans_eq ?_
  rw [integral_const_mul, fub_norm hz]
  simp

/-- **The photon function of a pair of masses** is the regulated propagator. -/
theorem photonOf_pair {μ M : ℝ} (h1 : 0 < (z + (μ : ℂ) ^ 2).re) (h2 : 0 < (z + (M : ℂ) ^ 2).re) :
    photonOf (ctReg μ M) z = (z + (μ : ℂ) ^ 2)⁻¹ - (z + (M : ℂ) ^ 2)⁻¹ := by
  have e : ∀ a : ℝ, (ctReg μ M a : ℂ) * exp (-(a * z)) =
      (a : ℂ) ^ 0 * exp (-(a * (z + (μ : ℂ) ^ 2))) -
        (a : ℂ) ^ 0 * exp (-(a * (z + (M : ℂ) ^ 2))) := fun a => by
    simp only [ctReg, ofReal_sub, ofReal_exp, pow_zero, one_mul, sub_mul, ← exp_add]
    push_cast
    ring_nf
  simp only [photonOf, e]
  rw [integral_sub (fub_integrable 0 h1) (fub_integrable 0 h2), fub_integral h1, fub_integral h2]
  simp

end One

/-! ### All parameters -/

section All

/-- The integrand of one parameter; `p` says that it is a photon parameter. -/
private noncomputable def fac (p : Prop) [Decidable p] (k : ℕ) (w : ℝ → ℝ) (d : ℂ) (t : ℝ) : ℂ :=
  (if p then (w t : ℂ) else 1) * ((t : ℂ) ^ k * exp (-(t * d)))

/-- The integral of one parameter, without the factorial. -/
private noncomputable def val (p : Prop) [Decidable p] (k : ℕ) (w : ℝ → ℝ) (d : ℂ) : ℂ :=
  if p then photonOf w d else (d ^ (k + 1))⁻¹

/-- The majorant of one parameter. -/
private noncomputable def maj (p : Prop) [Decidable p] (k : ℕ) (c : ℝ) (d : ℂ) : ℂ :=
  if p then ((d + c) ^ 2)⁻¹ else (d ^ (k + 1))⁻¹

variable {p : Prop} [Decidable p] {k : ℕ} {c : ℝ} {w : ℝ → ℝ} {d : ℂ}

private theorem fac_spec (hk : p → k = 0) (hw : p → PhotonWeight c w) (hd : ¬ p → 0 < d.re)
    (hp : p → 0 < (d + c).re) : IntegrableOn (fac p k w d) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), fac p k w d t = k.factorial * val p k w d := by
  by_cases h : p
  · have e : fac p k w d = fun t : ℝ => (w t : ℂ) * exp (-(t * d)) := by
      funext t; simp [fac, h, hk h]
    rw [e]
    exact ⟨(hw h).integrable (hp h), by simp [val, h, hk h, photonOf]⟩
  · have e : fac p k w d = fun t : ℝ => (t : ℂ) ^ k * exp (-(t * d)) := by
      funext t; simp [fac, h]
    rw [e]
    exact ⟨fub_integrable k (hd h), by rw [fub_integral (hd h)]; simp [val, h]⟩

private theorem inv_re_le {K : ℝ} {z : ℂ} (h1 : 0 < z.re) (h2 : ‖z‖ ≤ K * z.re) (j : ℕ) :
    (z.re ^ j)⁻¹ ≤ K ^ j * ‖(z ^ j)⁻¹‖ := by
  have hA : 0 < ‖z‖ := norm_pos_iff.2 fun h' => by simp [h'] at h1
  rw [norm_inv, norm_pow, ← div_eq_mul_inv, inv_le_comm₀ (by positivity)
    (div_pos (pow_pos (pos_of_mul_pos_left (hA.trans_le h2) h1.le) _) (by positivity)), inv_div,
    div_le_iff₀ (pow_pos (pos_of_mul_pos_left (hA.trans_le h2) h1.le) _), mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ hA.le h2 _

private theorem fac_bound {C K : ℝ} (hk : p → k = 0) (hw : p → PhotonWeight c w) (hC : 0 ≤ C)
    (hb : p → ∀ a, 0 < a → |w a| ≤ C * (a * Real.exp (-(c * a))))
    (hd : ¬ p → 0 < d.re ∧ ‖d‖ ≤ K * d.re)
    (hp : p → 0 < (d + c).re ∧ ‖d + c‖ ≤ K * (d + c).re) :
    ∫ t in Ioi (0 : ℝ), ‖fac p k w d t‖ ≤
      (if p then C * K ^ 2 else k.factorial * K ^ (k + 1)) * ‖maj p k c d‖ := by
  by_cases h : p
  · obtain ⟨h1, h2⟩ := hp h
    have e : fac p k w d = fun t : ℝ => (w t : ℂ) * exp (-(t * d)) := by
      funext t; simp [fac, h, hk h]
    rw [e]
    simp only [h, ite_true, maj]
    refine ((hw h).norm_integral_le (hb h) h1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_re_le h1 h2 2) hC
  · obtain ⟨h1, h2⟩ := hd h
    have e : ∫ t in Ioi (0 : ℝ), ‖fac p k w d t‖ =
        ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(t * d.re)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        have ht' : (0 : ℝ) < t := ht
        simp [fac, h, norm_exp, abs_of_pos ht']
    rw [e, fub_norm h1]
    simp only [h, ite_false, maj]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_re_le h1 h2 _) (Nat.cast_nonneg _)

variable {n : ℕ} (ph : Finset (Fin n)) (ν : Fin n → ℕ)

private theorem fub_restrict : (volume : Measure (Fin n → ℝ)).restrict {α | ∀ i, 0 < α i} =
    Measure.pi fun _ => volume.restrict (Ioi 0) := by
  rw [show {α : Fin n → ℝ | ∀ i, 0 < α i} = univ.pi fun _ => Ioi 0 by ext; simp,
    volume_pi, Measure.restrict_pi_pi]

private theorem fac_prod (w : Fin n → ℝ → ℝ) (D : Fin n → ℂ) (α : Fin n → ℝ) :
    (photonRegulator ph w α : ℂ) *
        ((∏ i, (α i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (α i : ℂ) * D i)) =
      ∏ i, fac (i ∈ ph) (ν i - 1) (w i) (D i) (α i) := by
  simp only [fac, Finset.prod_mul_distrib, ← exp_sum, Finset.sum_neg_distrib, photonRegulator,
    ofReal_prod, Finset.prod_ite_mem, Finset.univ_inter]

private theorem prod_split (hν : ∀ i, 1 ≤ ν i) (f : Fin n → ℂ) (D : Fin n → ℂ) :
    ∏ i, (if i ∈ ph then f i else (D i ^ (ν i - 1 + 1))⁻¹) =
      (∏ i ∈ ph, f i) * ∏ i ∈ phᶜ, (D i ^ ν i)⁻¹ := by
  rw [← Finset.prod_mul_prod_compl ph]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · exact Finset.prod_congr rfl fun i hi => by
      simp [Finset.mem_compl.1 hi, Nat.sub_add_cancel (hν i)]

end All

section Exchange

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {n : ℕ}
  (ph : Finset (Fin n)) (ν : Fin n → ℕ) {c : ℝ} {w : Fin n → ℝ → ℝ} {N : X → ℂ}
  {D : X → Fin n → ℂ} {K : ℝ}

omit [SFinite μ] in
/-- **Absolute convergence** in `x` and the Schwinger parameters together. -/
theorem integrable_schwinger_weight (hν : ∀ i, 1 ≤ ν i) (hph : ∀ i ∈ ph, ν i = 1)
    (hw : ∀ i ∈ ph, PhotonWeight c (w i)) (hN : Measurable N)
    (hDm : ∀ i, Measurable fun x => D x i)
    (hD : ∀ x, ∀ i ∉ ph, 0 < (D x i).re ∧ ‖D x i‖ ≤ K * (D x i).re)
    (hDph : ∀ x, ∀ i ∈ ph, 0 < (D x i + c).re ∧ ‖D x i + c‖ ≤ K * (D x i + c).re)
    (hint : Integrable (fun x => N x * ((∏ i ∈ ph, ((D x i + c) ^ 2)⁻¹) *
      ∏ i ∈ phᶜ, (D x i ^ ν i)⁻¹)) μ) :
    Integrable (fun z : X × (Fin n → ℝ) => N z.1 * ((photonRegulator ph w z.2 : ℂ) *
      ((∏ i, (z.2 i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (z.2 i : ℂ) * D z.1 i))))
      (μ.prod (volume.restrict {α | ∀ i, 0 < α i})) := by
  have hk : ∀ i, i ∈ ph → ν i - 1 = 0 := fun i h => by simp [hph i h]
  have hspec := fun x i => fac_spec (d := D x i) (hk i) (hw i) (fun h => (hD x i h).1)
    fun h => (hDph x i h).1
  choose! C hC0 hC using fun i (hi : i ∈ ph) => (hw i hi).exists_bound
  simp only [fac_prod ph ν, fub_restrict]
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ => volume.restrict (Ioi 0)
  let G : X → (Fin n → ℝ) → ℂ := fun x α =>
    N x * ∏ i, fac (i ∈ ph) (ν i - 1) (w i) (D x i) (α i)
  have hGm : AEStronglyMeasurable (Function.uncurry G) (μ.prod P) := by
    let G' : X × (Fin n → ℝ) → ℂ := fun z =>
      N z.1 * ∏ i, fac (i ∈ ph) (ν i - 1) ((Ioi 0).indicator (w i)) (D z.1 i) (z.2 i)
    have hm : Measurable G' := by
      refine (hN.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun i _ => ?_)
      have h1 : Measurable fun z : X × (Fin n → ℝ) => D z.1 i := (hDm i).comp measurable_fst
      have h2 : Measurable fun z : X × (Fin n → ℝ) => z.2 i :=
        (measurable_pi_apply i).comp measurable_snd
      unfold fac
      split_ifs with hi
      · have h3 := (hw i hi).meas.comp h2
        exact (measurable_ofReal.comp h3).mul (by fun_prop)
      · fun_prop
    have ha : ∀ᵐ α ∂P, ∀ i, 0 < α i := by
      have h := ae_restrict_mem (μ := (volume : Measure (Fin n → ℝ)))
        (s := {α | ∀ i, 0 < α i}) (by measurability)
      rwa [fub_restrict] at h
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with z hz
    simp only [G', G, Function.uncurry]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [fac, indicator_of_mem (mem_Ioi.2 (hz i))]
  refine (integrable_prod_iff hGm).2 ⟨.of_forall fun x =>
    (Integrable.fintype_prod fun i => (hspec x i).1).const_mul (N x), ?_⟩
  refine (hint.norm.const_mul (∏ i, if i ∈ ph then C i * K ^ 2 else
    (ν i - 1).factorial * K ^ (ν i - 1 + 1))).mono' hGm.norm.integral_prod_right'
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Function.uncurry, G, norm_mul, norm_prod]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (f := fun i t => ‖fac (i ∈ ph) (ν i - 1) (w i) (D x i) t‖), ← norm_prod, ← norm_prod,
    ← norm_mul, ← prod_split ph ν hν (fun i => ((D x i + c) ^ 2)⁻¹) (D x), norm_prod,
    mul_left_comm, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun i _ => integral_nonneg fun _ => norm_nonneg _) fun i _ => ?_) (norm_nonneg _)
  by_cases hi : i ∈ ph
  · exact fac_bound (hk i) (hw i) (hC0 i hi) (fun h => hC i h) (hD x i) (hDph x i)
  · exact fac_bound (C := 0) (hk i) (hw i) le_rfl (fun h => absurd h hi) (hD x i) (hDph x i)
      |>.trans_eq (by simp only [hi, ite_false]; rfl)

/-- The integral over the Schwinger parameters at fixed denominators. -/
theorem integral_schwinger_point (hν : ∀ i, 1 ≤ ν i) (hph : ∀ i ∈ ph, ν i = 1)
    (hw : ∀ i ∈ ph, PhotonWeight c (w i)) {D : Fin n → ℂ} (hD : ∀ i ∉ ph, 0 < (D i).re)
    (hDph : ∀ i ∈ ph, 0 < (D i + c).re) :
    ∫ α in {α : Fin n → ℝ | ∀ i, 0 < α i}, (photonRegulator ph w α : ℂ) *
        ((∏ i, (α i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (α i : ℂ) * D i)) =
      (∏ i, ((ν i - 1).factorial : ℂ)) *
        ((∏ i ∈ ph, photonOf (w i) (D i)) * ∏ i ∈ phᶜ, (D i ^ ν i)⁻¹) := by
  simp only [fac_prod]
  rw [fub_restrict, integral_fintype_prod_eq_prod, ← prod_split ph ν hν,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    (fac_spec (fun h => by simp [hph i h]) (hw i) (hD i) (hDph i)).2

/-- **Exchange of the integrals** over `x` and over the Schwinger parameters, for arbitrary
weights of the photons. -/
theorem integral_schwinger_weight (hν : ∀ i, 1 ≤ ν i) (hph : ∀ i ∈ ph, ν i = 1)
    (hw : ∀ i ∈ ph, PhotonWeight c (w i)) (hN : Measurable N)
    (hDm : ∀ i, Measurable fun x => D x i)
    (hD : ∀ x, ∀ i ∉ ph, 0 < (D x i).re ∧ ‖D x i‖ ≤ K * (D x i).re)
    (hDph : ∀ x, ∀ i ∈ ph, 0 < (D x i + c).re ∧ ‖D x i + c‖ ≤ K * (D x i + c).re)
    (hint : Integrable (fun x => N x * ((∏ i ∈ ph, ((D x i + c) ^ 2)⁻¹) *
      ∏ i ∈ phᶜ, (D x i ^ ν i)⁻¹)) μ) :
    (∏ i, ((ν i - 1).factorial : ℂ)) * ∫ x, N x * ((∏ i ∈ ph, photonOf (w i) (D x i)) *
        ∏ i ∈ phᶜ, (D x i ^ ν i)⁻¹) ∂μ =
      ∫ α in {α : Fin n → ℝ | ∀ i, 0 < α i}, (photonRegulator ph w α : ℂ) *
        ((∏ i, (α i : ℂ) ^ (ν i - 1)) * ∫ x, N x * exp (-∑ i, (α i : ℂ) * D x i) ∂μ) := by
  let F : X → (Fin n → ℝ) → ℂ := fun x α => N x * ((photonRegulator ph w α : ℂ) *
    ((∏ i, (α i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (α i : ℂ) * D x i)))
  have hG : Integrable (Function.uncurry F) (μ.prod (volume.restrict {α | ∀ i, 0 < α i})) :=
    integrable_schwinger_weight ph ν hν hph hw hN hDm hD hDph hint
  rw [← integral_const_mul]
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
    ((integral_integral_swap hG).trans (integral_congr_ae (.of_forall fun α => ?_)))
  · simp only [F]
    rw [integral_const_mul, integral_schwinger_point ph ν hν hph hw (fun i h => (hD x i h).1)
      fun i h => (hDph x i h).1, mul_left_comm]
  · simp only [F]
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)

omit [SFinite μ] in
/-- The function of `x` on the left side of the exchange is integrable. -/
theorem integrable_schwinger_left (hν : ∀ i, 1 ≤ ν i) (hph : ∀ i ∈ ph, ν i = 1)
    (hw : ∀ i ∈ ph, PhotonWeight c (w i)) (hN : Measurable N)
    (hDm : ∀ i, Measurable fun x => D x i)
    (hD : ∀ x, ∀ i ∉ ph, 0 < (D x i).re ∧ ‖D x i‖ ≤ K * (D x i).re)
    (hDph : ∀ x, ∀ i ∈ ph, 0 < (D x i + c).re ∧ ‖D x i + c‖ ≤ K * (D x i + c).re)
    (hint : Integrable (fun x => N x * ((∏ i ∈ ph, ((D x i + c) ^ 2)⁻¹) *
      ∏ i ∈ phᶜ, (D x i ^ ν i)⁻¹)) μ) :
    Integrable (fun x => N x * ((∏ i ∈ ph, photonOf (w i) (D x i)) *
      ∏ i ∈ phᶜ, (D x i ^ ν i)⁻¹)) μ := by
  have hG := (integrable_schwinger_weight ph ν hν hph hw hN hDm hD hDph hint).integral_prod_left
  have h0 : (∏ i, ((ν i - 1).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  refine (hG.const_mul (∏ i, ((ν i - 1).factorial : ℂ))⁻¹).congr (.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul, integral_schwinger_point ph ν hν hph hw (fun i h => (hD x i h).1)
    fun i h => (hDph x i h).1, mul_left_comm (N x), inv_mul_cancel_left₀ h0]

/-- The function of the Schwinger parameters on the right side of the exchange is integrable. -/
theorem integrable_schwinger_right (hν : ∀ i, 1 ≤ ν i) (hph : ∀ i ∈ ph, ν i = 1)
    (hw : ∀ i ∈ ph, PhotonWeight c (w i)) (hN : Measurable N)
    (hDm : ∀ i, Measurable fun x => D x i)
    (hD : ∀ x, ∀ i ∉ ph, 0 < (D x i).re ∧ ‖D x i‖ ≤ K * (D x i).re)
    (hDph : ∀ x, ∀ i ∈ ph, 0 < (D x i + c).re ∧ ‖D x i + c‖ ≤ K * (D x i + c).re)
    (hint : Integrable (fun x => N x * ((∏ i ∈ ph, ((D x i + c) ^ 2)⁻¹) *
      ∏ i ∈ phᶜ, (D x i ^ ν i)⁻¹)) μ) :
    IntegrableOn (fun α : Fin n → ℝ => (photonRegulator ph w α : ℂ) *
      ((∏ i, (α i : ℂ) ^ (ν i - 1)) * ∫ x, N x * exp (-∑ i, (α i : ℂ) * D x i) ∂μ))
      {α | ∀ i, 0 < α i} := by
  have hG := (integrable_schwinger_weight ph ν hν hph hw hN hDm hD hDph hint).integral_prod_right
  refine hG.congr (.of_forall fun α => ?_)
  simp only
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by ring)

end Exchange

end QED.FourLoop.SetThree

end
