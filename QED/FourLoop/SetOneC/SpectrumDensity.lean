/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumValue
public import QED.FourLoop.SetOne.DispSeries

/-!
# Spectral densities of the parts of a word

The function `part S` times a power `s ^ e` of the square of the external momentum, with `2 e` at
most the number of lines which occur in `S`, is a finite sum of spectral densities without powers
of `s` (`part_series`). The power is absorbed in the mass term,
`least * s = term - (mass² - i ε)`. The division by `least ^ e` is harmless, since the residuals
of the lines which occur in `S` are at most `√least` times the inverse square roots of the
parameters, and the coefficient is integrable against these.

The density needs `0 < least ≤ 1 / 4`, so that `least = ξ (1 - ξ)` with `ξ ∈ (0, 1)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.WickModel QED.ChainPilot.Dispersion
open QED.ChainPilot.Spectral (Scalar)
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.ChengWu (openSimplex)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {L m : ℕ} {a : Fin (m + 1) → Fin L → ℤ} {c M : Fin (m + 1) → ℝ}
  {τ : Word m} {ε μ₀ : ℝ}

/-- The bounds on the coefficient of the square of the external momentum. -/
def Threshold (a : Fin (m + 1) → Fin L → ℤ) (c : Fin (m + 1) → ℝ) : Prop :=
  ∀ x ∈ openSimplex m, 0 < least a c x ∧ least a c x ≤ 1 / 4

/-- The variable `ξ` with `ξ (1 - ξ) = least`. -/
def split (a : Fin (m + 1) → Fin L → ℤ) (c : Fin (m + 1) → ℝ) (x : Fin m → ℝ) : ℝ :=
  (1 - √(1 - 4 * least a c x)) / 2

theorem split_mul (h : Threshold a c) {x : Fin m → ℝ} (hx : x ∈ openSimplex m) :
    split a c x * (1 - split a c x) = least a c x := by
  have h1 := Real.sq_sqrt (show 0 ≤ 1 - 4 * least a c x by linarith [(h x hx).2])
  unfold split
  nlinarith

theorem split_mem (h : Threshold a c) {x : Fin m → ℝ} (hx : x ∈ openSimplex m) :
    split a c x ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := h x hx
  have h3 : √(1 - 4 * least a c x) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have h4 := Real.sqrt_nonneg (1 - 4 * least a c x)
  constructor <;> unfold split <;> linarith

theorem massSq_ge (h₀ : 0 ≤ μ₀) (hM : ∀ i, μ₀ ≤ M i) {x : Fin m → ℝ} (hx : x ∈ simplexSet m) :
    μ₀ ^ 2 ≤ massSq M x := by
  obtain ⟨h0, h1⟩ := simplexPoint_mem_stdSimplex hx
  calc μ₀ ^ 2 = ∑ i, simplexPoint x i * μ₀ ^ 2 := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ (hM i) 2) (h0 i)

theorem massSq_nonneg {x : Fin m → ℝ} (hx : x ∈ simplexSet m) : 0 ≤ massSq M x :=
  Finset.sum_nonneg fun i _ => mul_nonneg ((simplexPoint_mem_stdSimplex hx).1 i) (sq_nonneg _)

theorem massSq_le {x : Fin m → ℝ} (hx : x ∈ simplexSet m) : massSq M x ≤ ∑ i, M i ^ 2 := by
  obtain ⟨h0, h1⟩ := simplexPoint_mem_stdSimplex hx
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [← h1]
  exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

/-- The weight of the density. -/
def densWeight (a : Fin (m + 1) → Fin L → ℤ) (c M : Fin (m + 1) → ℝ)
    (τ : Word m) (S : Finset (Place m)) (e j : ℕ) (ε : ℝ)
    (x : Fin m → ℝ) : ℂ :=
  (∏ p ∈ S, (resid a c x p.1 : ℂ)) * ((least a c x : ℂ) ^ e)⁻¹ * coef a τ S x *
    (-((massSq M x : ℂ) - (ε : ℂ) * I)) ^ j

theorem densWeight_le (ht : Threshold a c) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ x ∈ openSimplex m, ∀ i, |resid a c x i| ≤ B) (hm : 0 < m) {S : Finset (Place m)} {e : ℕ}
    (he : 2 * e ≤ (lines S).card) (j : ℕ) (hε : 0 < ε) (h1 : ε ≤ 1) {x : Fin m → ℝ}
    (hx : x ∈ openSimplex m) : ‖densWeight a c M τ S e j ε x‖ ≤
      (B ^ S.card * ((∏ i ∈ lines S, (√(simplexPoint x i))⁻¹) * ‖coef a τ S x‖)) *
        (∑ i, M i ^ 2 + 1) ^ j := by
  obtain ⟨hl, hl'⟩ := ht x hx
  have hxs := open_mem hm hx
  have h2 := resid_prod_le hB (hb x hx) hx hxs S
  have h6 : 0 ≤ B ^ S.card := by positivity
  have h3 : 0 ≤ ∏ i ∈ lines S, (√(simplexPoint x i))⁻¹ :=
    Finset.prod_nonneg fun _ _ => by positivity
  have h4 : √(least a c x) ^ (lines S).card ≤ least a c x ^ e := by
    calc √(least a c x) ^ (lines S).card ≤ √(least a c x) ^ (2 * e) :=
          pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith)) he
      _ = _ := by rw [pow_mul, Real.sq_sqrt hl.le]
  have h5 : ‖-((massSq M x : ℂ) - (ε : ℂ) * I)‖ ≤ ∑ i, M i ^ 2 + 1 := by
    rw [norm_neg]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (massSq_nonneg hxs), Real.norm_of_nonneg hε.le]
    exact add_le_add (massSq_le hxs) h1
  unfold densWeight
  rw [← mul_assoc (B ^ S.card), norm_mul, norm_mul, norm_mul, norm_prod, norm_inv,
    norm_pow, norm_pow]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) h5 j) (by positivity) (by positivity)
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hl e), mul_comm _ (least a c x ^ e)]
  rw [mul_left_comm]
  exact h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 h3) h6)

/-- **The density.** -/
def density (h : Convergent a τ) (ht : Threshold a c) (h₀ : 0 ≤ μ₀) (hM : ∀ i, μ₀ ≤ M i)
    {S : Finset (Place m)} (hS : S ⊆ marked τ) {e : ℕ} (he : 2 * e ≤ (lines S).card) (j : ℕ) :
    Density μ₀ (volume.restrict (simplexSet m)) where
  M x := √(massSq M x)
  x := split a c
  w := densWeight a c M τ S e j
  mass := measurable_massSq.sqrt
  arg := by
    have := measurable_least (a := a) (c := c)
    unfold split
    fun_prop
  lo := by
    filter_upwards [ae_open h.pos] with x hx
    exact Real.le_sqrt_of_sq_le (massSq_ge h₀ hM (open_mem h.pos hx))
  mem := by
    filter_upwards [ae_open h.pos] with x hx
    exact split_mem ht hx
  majorant := by
    obtain ⟨B, hB, hb⟩ := resid_bounded h.span c
    refine ⟨_, ((integrable_coef h hS).const_mul (B ^ S.card)).mul_const
      ((∑ i, M i ^ 2 + 1) ^ j), fun ε hε h1 =>
      ⟨?_, ?_⟩⟩
    · unfold densWeight
      refine ((AEStronglyMeasurable.mul ?_ ?_).mul (measurable_coef S)).mul ?_
      · exact (Finset.measurable_prod _ fun i _ =>
          measurable_ofReal.comp (measurable_resid i.1)).aestronglyMeasurable
      · exact ((measurable_ofReal.comp measurable_least).pow_const e).inv.aestronglyMeasurable
      · exact ((((measurable_ofReal.comp measurable_massSq).sub_const _).neg).pow_const
          j).aestronglyMeasurable
    · filter_upwards [ae_open h.pos] with x hx
      exact densWeight_le ht hB hb h.pos he j hε h1 hx
  lim := by
    refine Eventually.of_forall fun x => ?_
    have hc : Continuous fun ε : ℝ => densWeight a c M τ S e j ε x := by
      unfold densWeight
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem den_split (ht : Threshold a c) {x : Fin m → ℝ} (hx : x ∈ openSimplex m) (hm : 0 < m)
    (ε s : ℝ) : den √(massSq M x) (split a c x) ε s = term a c M ε s x := by
  rw [den, vacuumPolarizationFeynmanMass, split_mul ht hx,
    Real.sq_sqrt (massSq_nonneg (open_mem hm hx)), term]

/-- **The spectral form of a part.** -/
theorem part_series (h : Convergent a τ) (ht : Threshold a c) (h₀ : 0 ≤ μ₀)
    (hM : ∀ i, μ₀ ≤ M i) {S : Finset (Place m)} (hS : S ⊆ marked τ) {e : ℕ}
    (he : 2 * e ≤ (lines S).card) : ∃ F : Scalar, Series μ₀ 0 F ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℝ,
      (s : ℂ) ^ e * part a c M τ S ε s = F ε s := by
  classical
  have hcard := Finset.card_sdiff_add_card_eq_card hS
  have hdeg := h.degree
  have hle : (lines S).card ≤ S.card := Finset.card_image_le
  have hp : e ≤ power τ L S := by unfold power; omega
  let G : ℕ → Scalar := fun i => (density h ht h₀ hM hS he (e - i)).val (power τ L S - i)
  have hsum : ∀ I : Finset ℕ, Series μ₀ 0 (fun ε s => ∑ i ∈ I, (e.choose i : ℂ) * G i ε s) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simpa using Series.zero (m := μ₀) (n := 0)
    | insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      refine (Series.times ?_ _).add ih
      have h1 := Series.atom (density h ht h₀ hM hS he (e - i)) (power τ L S - i) (le_refl 0)
      have h2 : QED.ChainPilot.Spectral.power (G i) 0 = G i := by
        funext ε s
        simp [QED.ChainPilot.Spectral.power]
      exact h2 ▸ h1
  refine ⟨_, hsum (Finset.range (e + 1)), fun ε hε h1 s => ?_⟩
  have hint : ∀ i, Integrable ((density h ht h₀ hM hS he (e - i)).line (power τ L S - i) ε s)
      (volume.restrict (simplexSet m)) := fun i =>
    Density.line_integrable _ _ hε h1 s
  simp only [G, Density.val, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (hint i).const_mul _, part, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_open h.pos] with x hx
  have hl : (least a c x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ht x hx).1.ne'
  have ht0 : term a c M ε s x ≠ 0 := norm_pos_iff.mp (hε.trans_le (norm_term_ge hε s x))
  have h2 : (s : ℂ) ^ e = ((least a c x : ℂ) ^ e)⁻¹ * ∑ i ∈ Finset.range (e + 1),
      term a c M ε s x ^ i * (-((massSq M x : ℂ) - (ε : ℂ) * I)) ^ (e - i) * (e.choose i : ℂ) := by
    rw [← add_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hl), ← mul_pow]
    congr 1
    simp only [term]
    push_cast
    ring
  rw [h2, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ power τ L S := by have := Finset.mem_range.mp hi; omega
  have h3 : term a c M ε s x ^ i * (term a c M ε s x ^ power τ L S)⁻¹ =
      (term a c M ε s x ^ (power τ L S - i))⁻¹ := by
    rw [pow_sub₀ _ ht0 hi', mul_inv, inv_inv, mul_comm]
  simp only [Density.line, density, den_split ht hx h.pos, densWeight]
  rw [← h3]
  ring

end

end QED.FourLoop.DressedLoop.Spectrum

end
