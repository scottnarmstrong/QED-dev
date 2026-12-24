/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEInterior
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Schwinger parameters with complex denominators, and the exchange of the integrals

`integral_schwinger`: for denominators with positive real part the integral over the positive
orthant of the regulator times `∏ αᵢ ^ (νᵢ - 1) exp (-∑ αᵢ Dᵢ)` is a product of factorials, inverse
powers and, for the photon parameters, differences of two inverses.

`integral_schwinger_swap`: if the denominators depend on `x` and satisfy `‖D‖ ≤ C Re D`, the
integrals over `x` and over the parameters may be exchanged. The only integrability hypothesis is
that of the function of `x` after the integration over the parameters: the parameter integral of the
norm is the same product at the real parts, at most a constant times the norm of the product.
-/

public section

open Complex MeasureTheory Filter Topology Set
open QED.ThreeLoopE.SetEShp (setERegulator)

namespace QED.ChainProof.SetEThree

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

/-- The integrand of one parameter; `p` says that it is a photon parameter. -/
private noncomputable def fubFac (p : Prop) [Decidable p] (k : ℕ) (a b : ℝ) (d : ℂ) (t : ℝ) : ℂ :=
  (if p then ((Real.exp (-(a ^ 2 * t)) - Real.exp (-(b ^ 2 * t)) : ℝ) : ℂ) else 1) *
    ((t : ℂ) ^ k * exp (-(t * d)))

/-- The integral of one parameter, without the factorial. -/
private noncomputable def fubVal (p : Prop) [Decidable p] (k : ℕ) (a b : ℝ) (d : ℂ) : ℂ :=
  if p then (d + (a : ℂ) ^ 2)⁻¹ - (d + (b : ℂ) ^ 2)⁻¹ else (d ^ (k + 1))⁻¹

section One

variable {p : Prop} [Decidable p] {k : ℕ} {a b : ℝ} {d : ℂ}

private theorem fubFac_photon (hp : p) (hk : p → k = 0) (t : ℝ) : fubFac p k a b d t =
    (t : ℂ) ^ 0 * exp (-(t * (d + (a : ℂ) ^ 2))) -
      (t : ℂ) ^ 0 * exp (-(t * (d + (b : ℂ) ^ 2))) := by
  simp only [fubFac, hp, hk hp, ite_true, ofReal_sub, ofReal_exp, pow_zero, one_mul, sub_mul,
    ← exp_add]
  push_cast
  ring_nf

private theorem fubFac_spec (hk : p → k = 0) (hd : ¬ p → 0 < d.re)
    (ha : p → 0 < (d + (a : ℂ) ^ 2).re) (hb : p → 0 < (d + (b : ℂ) ^ 2).re) :
    IntegrableOn (fubFac p k a b d) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), fubFac p k a b d t = k.factorial * fubVal p k a b d := by
  by_cases hp : p
  · have h1 := fub_integrable 0 (ha hp)
    have h2 := fub_integrable 0 (hb hp)
    rw [funext (fubFac_photon (a := a) (b := b) (d := d) hp hk)]
    refine ⟨h1.sub h2, ?_⟩
    rw [integral_sub h1 h2, fub_integral (ha hp), fub_integral (hb hp)]
    simp [fubVal, hp, hk hp]
  · have e : fubFac p k a b d = fun t : ℝ => (t : ℂ) ^ k * exp (-(t * d)) := by
      funext t; simp [fubFac, hp]
    rw [e]
    exact ⟨fub_integrable k (hd hp), by rw [fub_integral (hd hp)]; simp [fubVal, hp]⟩

private theorem fubFac_norm (ha : 0 ≤ a) (hab : a ≤ b) {t : ℝ} (ht : 0 < t) :
    ((‖fubFac p k a b d t‖ : ℝ) : ℂ) = fubFac p k a b (d.re : ℂ) t := by
  have h : 0 ≤ Real.exp (-(a ^ 2 * t)) - Real.exp (-(b ^ 2 * t)) :=
    sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) ht.le)))
  have e : ‖exp (-(t * d))‖ = Real.exp (-(t * d.re)) := by simp [norm_exp]
  unfold fubFac
  rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.le, e]
  split_ifs
  · rw [norm_real, Real.norm_of_nonneg h]; push_cast; rfl
  · rw [norm_one]; push_cast; rfl

/-- The integral of the norm is at most a constant times the norm of the integral. -/
private theorem fubFac_bound (hk : p → k = 0) (h0 : 0 ≤ a) (hab : a ≤ b) {C : ℝ} (hC : 1 ≤ C)
    (hd : ¬ p → 0 < d.re ∧ ‖d‖ ≤ C * d.re)
    (hdp : p → ∀ s : ℝ, s = a ∨ s = b →
      0 < (d + (s : ℂ) ^ 2).re ∧ ‖d + (s : ℂ) ^ 2‖ ≤ C * (d + (s : ℂ) ^ 2).re) :
    ∫ t in Ioi (0 : ℝ), ‖fubFac p k a b d t‖ ≤
      C ^ (k + 2) * (k.factorial * ‖fubVal p k a b d‖) := by
  have hre : ∀ s : ℝ, (d + (s : ℂ) ^ 2).re = d.re + s ^ 2 := fun s => by
    rw [add_re, ← ofReal_pow, ofReal_re]
  have hre' : ∀ s : ℝ, ((d.re : ℂ) + (s : ℂ) ^ 2).re = d.re + s ^ 2 := fun s => by
    rw [add_re, ← ofReal_pow, ofReal_re, ofReal_re]
  have hspec := (fubFac_spec (k := k) (d := (d.re : ℂ)) (a := a) (b := b) hk
    (fun hp => by simpa using (hd hp).1)
    (fun hp => by rw [hre', ← hre]; exact (hdp hp a (.inl rfl)).1)
    fun hp => by rw [hre', ← hre]; exact (hdp hp b (.inr rfl)).1).2
  have hn : ((∫ t in Ioi (0 : ℝ), ‖fubFac p k a b d t‖ : ℝ) : ℂ) =
      k.factorial * fubVal p k a b (d.re : ℂ) := by
    rw [← hspec]
    exact integral_ofReal.symm.trans
      (setIntegral_congr_fun measurableSet_Ioi fun t ht => fubFac_norm h0 hab ht)
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), ‖fubFac p k a b d t‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have hn' := congrArg norm hn
  rw [norm_real, Real.norm_of_nonneg hnn, norm_mul, Complex.norm_natCast] at hn'
  rw [hn', mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hC0 : 0 < C := one_pos.trans_le hC
  by_cases hp : p
  · obtain ⟨a1, a2⟩ := hdp hp a (.inl rfl)
    obtain ⟨b1, b2⟩ := hdp hp b (.inr rfl)
    have key : ∀ z : ℂ, z + (a : ℂ) ^ 2 ≠ 0 → z + (b : ℂ) ^ 2 ≠ 0 →
        ‖(z + (a : ℂ) ^ 2)⁻¹ - (z + (b : ℂ) ^ 2)⁻¹‖ =
          |b ^ 2 - a ^ 2| * (‖z + (a : ℂ) ^ 2‖ * ‖z + (b : ℂ) ^ 2‖)⁻¹ := fun z h1 h2 => by
      rw [inv_sub_inv h1 h2, norm_div, norm_mul, div_eq_mul_inv, ← Real.norm_eq_abs, ← norm_real]
      congr 2
      push_cast
      ring
    have hne : ∀ {z : ℂ}, 0 < z.re → z ≠ 0 := fun h h' => by simp [h'] at h
    have hr : ∀ s : ℝ, 0 < (d + (s : ℂ) ^ 2).re →
        ‖(d.re : ℂ) + (s : ℂ) ^ 2‖ = (d + (s : ℂ) ^ 2).re := fun s h => by
      rw [hre] at h ⊢
      rw [← ofReal_pow, ← ofReal_add, norm_real, Real.norm_of_nonneg h.le]
    simp only [fubVal, hp, ite_true, hk hp, zero_add]
    rw [key _ (hne (by rw [hre', ← hre]; exact a1)) (hne (by rw [hre', ← hre]; exact b1)),
      key _ (hne a1) (hne b1), hr a a1, hr b b1, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hA := norm_pos_iff.2 (hne a1)
    have hB := norm_pos_iff.2 (hne b1)
    rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div,
      div_le_iff₀ (by positivity)]
    calc _ ≤ (C * (d + (a : ℂ) ^ 2).re) * (C * (d + (b : ℂ) ^ 2).re) :=
          mul_le_mul a2 b2 hB.le (by positivity)
      _ = _ := by ring
  · obtain ⟨h1, h2⟩ := hd hp
    have hA : 0 < ‖d‖ := norm_pos_iff.2 fun h' => by simp [h'] at h1
    simp only [fubVal, hp, ite_false, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg h1.le]
    rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div,
      div_le_iff₀ (by positivity)]
    calc _ ≤ (C * d.re) ^ (k + 1) := pow_le_pow_left₀ hA.le h2 _
      _ = d.re ^ (k + 1) * C ^ (k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (by omega)) (by positivity)

end One

/-! ### All parameters -/

section All

variable {n : ℕ} (ph : Finset (Fin n)) (ν : Fin n → ℕ)

private theorem fub_restrict : (volume : Measure (Fin n → ℝ)).restrict {α | ∀ i, 0 < α i} =
    Measure.pi fun _ => volume.restrict (Ioi 0) := by
  rw [show {α : Fin n → ℝ | ∀ i, 0 < α i} = univ.pi fun _ => Ioi 0 by ext; simp,
    volume_pi, Measure.restrict_pi_pi]

private theorem fubFac_prod (m mγ Λ : ℝ) (D : Fin n → ℂ) (α : Fin n → ℝ) :
    (setERegulator ph m (mγ, Λ) α : ℂ) *
        ((∏ i, (α i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (α i : ℂ) * D i)) =
      ∏ i, fubFac (i ∈ ph) (ν i - 1) (mγ / m) (Λ / m) (D i) (α i) := by
  simp only [fubFac, Finset.prod_mul_distrib, ← exp_sum, Finset.sum_neg_distrib, setERegulator,
    ofReal_prod, Finset.prod_ite_mem, Finset.univ_inter]

private theorem fubVal_prod (hν : ∀ i, 1 ≤ ν i) (a b : ℝ) (D : Fin n → ℂ) :
    ∏ i, fubVal (i ∈ ph) (ν i - 1) a b (D i) =
      (∏ i ∈ ph, ((D i + (a : ℂ) ^ 2)⁻¹ - (D i + (b : ℂ) ^ 2)⁻¹)) * ∏ i ∈ phᶜ, (D i ^ ν i)⁻¹ := by
  rw [← Finset.prod_mul_prod_compl ph]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [fubVal, hi]
  · exact Finset.prod_congr rfl fun i hi => by
      simp [fubVal, Finset.mem_compl.1 hi, Nat.sub_add_cancel (hν i)]

end All

/-- **Schwinger parameters for complex denominators**, with the regulator of the photons. -/
theorem integral_schwinger {n : ℕ} (ph : Finset (Fin n)) (ν : Fin n → ℕ) (hν : ∀ i, 1 ≤ ν i)
    (hph : ∀ i ∈ ph, ν i = 1) (m mγ Λ : ℝ) {D : Fin n → ℂ} (hD : ∀ i ∉ ph, 0 < (D i).re)
    (hDγ : ∀ i ∈ ph, 0 < (D i + ((mγ / m : ℝ) : ℂ) ^ 2).re)
    (hDΛ : ∀ i ∈ ph, 0 < (D i + ((Λ / m : ℝ) : ℂ) ^ 2).re) :
    ∫ α in {α : Fin n → ℝ | ∀ i, 0 < α i}, (setERegulator ph m (mγ, Λ) α : ℂ) *
        ((∏ i, (α i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (α i : ℂ) * D i)) =
      (∏ i, ((ν i - 1).factorial : ℂ)) *
        ((∏ i ∈ ph, ((D i + ((mγ / m : ℝ) : ℂ) ^ 2)⁻¹ - (D i + ((Λ / m : ℝ) : ℂ) ^ 2)⁻¹)) *
          ∏ i ∈ phᶜ, (D i ^ ν i)⁻¹) := by
  simp only [fubFac_prod]
  rw [fub_restrict, integral_fintype_prod_eq_prod, ← fubVal_prod ph ν hν, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    (fubFac_spec (fun h => by simp [hph i h]) (hD i) (hDγ i) (hDΛ i)).2

/-- **Exchange of the integrals** over `x` and over the Schwinger parameters. -/
theorem integral_schwinger_swap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {n : ℕ} (ph : Finset (Fin n)) (ν : Fin n → ℕ) (hν : ∀ i, 1 ≤ ν i) (hph : ∀ i ∈ ph, ν i = 1)
    {m mγ Λ : ℝ} (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ < Λ)
    {N : X → ℂ} {D : X → Fin n → ℂ} (hN : Measurable N) (hDm : ∀ i, Measurable fun x => D x i)
    {C : ℝ} (hD : ∀ x, ∀ i ∉ ph, 0 < (D x i).re ∧ ‖D x i‖ ≤ C * (D x i).re)
    (hDph : ∀ x, ∀ i ∈ ph, ∀ s : ℝ, s = mγ / m ∨ s = Λ / m →
      0 < (D x i + (s : ℂ) ^ 2).re ∧ ‖D x i + (s : ℂ) ^ 2‖ ≤ C * (D x i + (s : ℂ) ^ 2).re)
    (hint : Integrable (fun x => N x *
      ((∏ i ∈ ph, ((D x i + ((mγ / m : ℝ) : ℂ) ^ 2)⁻¹ - (D x i + ((Λ / m : ℝ) : ℂ) ^ 2)⁻¹)) *
        ∏ i ∈ phᶜ, (D x i ^ ν i)⁻¹)) μ) :
    (∏ i, ((ν i - 1).factorial : ℂ)) * ∫ x, N x *
      ((∏ i ∈ ph, ((D x i + ((mγ / m : ℝ) : ℂ) ^ 2)⁻¹ - (D x i + ((Λ / m : ℝ) : ℂ) ^ 2)⁻¹)) *
        ∏ i ∈ phᶜ, (D x i ^ ν i)⁻¹) ∂μ =
    ∫ α in {α : Fin n → ℝ | ∀ i, 0 < α i}, (setERegulator ph m (mγ, Λ) α : ℂ) *
      ((∏ i, (α i : ℂ) ^ (ν i - 1)) * ∫ x, N x * exp (-∑ i, (α i : ℂ) * D x i) ∂μ) := by
  set a := mγ / m
  set b := Λ / m
  have ha : 0 ≤ a := (div_pos hmγ hm).le
  have hab : a ≤ b := div_le_div_of_nonneg_right hΛ.le hm.le
  have hk : ∀ i, i ∈ ph → ν i - 1 = 0 := fun i h => by simp [hph i h]
  have mono : ∀ {z : ℂ}, 0 < z.re ∧ ‖z‖ ≤ C * z.re → 0 < z.re ∧ ‖z‖ ≤ max C 1 * z.re :=
    fun h => ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h.1.le)⟩
  have hspec := fun x i => fubFac_spec (a := a) (b := b) (hk i) (fun h => (hD x i h).1)
    (fun h => (hDph x i h a (.inl rfl)).1) fun h => (hDph x i h b (.inr rfl)).1
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ => volume.restrict (Ioi 0)
  let G : X → (Fin n → ℝ) → ℂ := fun x α =>
    N x * ∏ i, fubFac (i ∈ ph) (ν i - 1) a b (D x i) (α i)
  have hGm : Measurable (Function.uncurry G) := by
    refine (hN.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun i _ => ?_)
    have h1 : Measurable fun z : X × (Fin n → ℝ) => D z.1 i := (hDm i).comp measurable_fst
    have h2 : Measurable fun z : X × (Fin n → ℝ) => z.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    unfold fubFac
    split_ifs <;> fun_prop
  have hG : Integrable (Function.uncurry G) (μ.prod P) := by
    refine (integrable_prod_iff hGm.aestronglyMeasurable).2 ⟨.of_forall fun x =>
      (Integrable.fintype_prod fun i => (hspec x i).1).const_mul (N x), ?_⟩
    refine (hint.norm.const_mul (∏ i, max C 1 ^ (ν i - 1 + 2) * (ν i - 1).factorial)).mono'
      hGm.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry, G, norm_mul, norm_prod]
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (f := fun i t => ‖fubFac (i ∈ ph) (ν i - 1) a b (D x i) t‖), ← norm_prod, ← norm_prod,
      ← norm_mul, ← fubVal_prod ph ν hν, norm_prod, mul_left_comm, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => integral_nonneg fun _ => norm_nonneg _) fun i _ => ?_) (norm_nonneg _)
    rw [mul_assoc]
    exact fubFac_bound (hk i) ha hab (le_max_right _ _) (fun h => mono (hD x i h))
      fun h s hs => mono (hDph x i h s hs)
  rw [fub_restrict, ← integral_const_mul]
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
    ((integral_integral_swap hG).trans (integral_congr_ae (.of_forall fun α => ?_)))
  · have h := integral_schwinger ph ν hν hph m mγ Λ (fun i h => (hD x i h).1)
      (fun i h => (hDph x i h a (.inl rfl)).1) fun i h => (hDph x i h b (.inr rfl)).1
    simp only [fubFac_prod, fub_restrict] at h
    simp only [G]
    rw [integral_const_mul, h, mul_left_comm]
  · simp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [G]
    rw [← fubFac_prod ph ν m mγ Λ]
    ring

end QED.ChainProof.SetEThree

end
