/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumWord
public import QED.FourLoop.SetOneC.SpectrumBounded
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The value of a word

`word_value` writes the energy-first loop integral of a word over the product of its denominators
as a finite sum, over the sets `S` of marked places, of the product of the components of the
external momentum on `S` times `part S`, a function of the square of the external momentum. The
function `part S` is an integral over the simplex (`part`). Its coefficient stays integrable
after multiplication with the inverse square roots of the parameters of the lines which occur in
`S` (`integrable_coef`).
-/

@[expose] public section

open Complex MeasureTheory Filter Matrix MvPolynomial
open QED.WickModel QED.PowerCounting QED.TwoLoop
open QED.ChainProof.SetALinkV (nu nu_pos one_le_nu)
open QED.TwoLoop.Bridge (propDenom)
open QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.ChengWu (openSimplex)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {L m : ℕ} {a : Fin (m + 1) → Fin L → ℤ} {c M : Fin (m + 1) → ℝ}
  {τ : Word m} {ε : ℝ}

theorem measurable_quadMat (s t : Fin L) : Measurable fun x : Fin m → ℝ => quadMat a x s t := by
  have := measurable_point (m := m)
  simp only [quadMat, QED.Integration.LoopParam.symanzikMatrix, of_apply]
  fun_prop

theorem measurable_inv_quadMat (s t : Fin L) :
    Measurable fun x : Fin m → ℝ => (quadMat a x)⁻¹ s t := by
  have h : ∀ i j, Measurable fun x : Fin m → ℝ => quadMat a x i j := measurable_quadMat
  have hdet : ∀ B : (Fin m → ℝ) → Matrix (Fin L) (Fin L) ℝ,
      (∀ i j, Measurable fun x => B x i j) → Measurable fun x => (B x).det := by
    intro B hB
    simp only [Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ => ?_
    exact (Finset.measurable_prod _ fun i _ => hB _ _).const_smul _
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_apply]
  refine (hdet _ h).inv.mul (hdet _ fun i j => ?_)
  by_cases hi : i = t
  · subst hi
    simp only [Matrix.updateRow_self]
    exact measurable_const
  · simp only [Matrix.updateRow_ne hi]
    exact h i j

theorem measurable_shift (s : Fin L) : Measurable fun x : Fin m → ℝ => shift a c x s := by
  have h2 := measurable_point (m := m)
  have h : (fun x : Fin m → ℝ => shift a c x s) = fun x => ∑ t, (quadMat a x)⁻¹ s t *
      ∑ i, simplexPoint x i * rows a i t * c i := rfl
  rw [h]
  exact Finset.measurable_sum _ fun t _ => (measurable_inv_quadMat s t).mul
    (Finset.measurable_sum _ fun i _ => ((h2 i).mul_const _).mul_const _)

theorem measurable_resid (i : Fin (m + 1)) : Measurable fun x : Fin m → ℝ => resid a c x i := by
  have h1 := measurable_shift (a := a) (c := c)
  unfold resid
  fun_prop

theorem measurable_least : Measurable fun x : Fin m → ℝ => least a c x := by
  have h1 := measurable_resid (a := a) (c := c)
  have h2 := measurable_point (m := m)
  unfold least
  fun_prop

theorem measurable_massSq : Measurable fun x : Fin m → ℝ => massSq M x := by
  have h2 := measurable_point (m := m)
  unfold massSq
  fun_prop

theorem measurable_coef (S : Finset (Place m)) :
    AEStronglyMeasurable (coef a τ S) (volume.restrict (simplexSet m)) := by
  unfold coef
  split_ifs
  swap
  · exact aestronglyMeasurable_const
  simp only [wickConst]
  refine AEStronglyMeasurable.mul_const ?_ _
  unfold wickIntegral
  have h1 : Measurable fun p : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclQuad (quadMat a p.1) p.2 := by
    have h : ∀ i j, Measurable fun p : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
        quadMat a p.1 i j := fun i j =>
      (measurable_quadMat i j).comp measurable_fst
    unfold euclQuad
    fun_prop
  have h2 : Continuous fun ℓ : Fin L → Fin 4 → ℝ =>
      eval (wickArg ℓ) (wordPoly a τ (marked τ \ S)) := by
    refine (MvPolynomial.continuous_eval _).comp ?_
    unfold wickArg
    refine continuous_pi fun j => ?_
    split_ifs <;> fun_prop
  have h3 : Measurable fun p : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
      eval (wickArg p.2) (wordPoly a τ (marked τ \ S)) *
        ((((euclQuad (quadMat a p.1) p.2 : ℝ) : ℂ) + (1 - I)) ^ (m + 1))⁻¹ :=
    (h2.measurable.comp measurable_snd).mul
      (((measurable_ofReal.comp h1).add_const _).pow_const _).inv
  exact (h3.stronglyMeasurable.integral_prod_right').aestronglyMeasurable

/-- The hypotheses on a word: the rows span, and the power counting majorant is integrable for
energies and for four-momenta. -/
structure Convergent (a : Fin (m + 1) → Fin L → ℤ) (τ : Word m) :
    Prop where
  pos : 0 < m
  span : Spanning a
  degree : (marked τ).card + 4 * L < 2 * (m + 1)
  one : Integrable (factorBound (E := ℝ) a fun i => 2 - deg τ i)
  four : Integrable (factorBound (E := Fin 4 → ℝ) a fun i => 2 - deg τ i)

/-- **The coefficients are integrable**, also with inverse square roots of the parameters. -/
theorem integrable_coef (h : Convergent a τ) {S : Finset (Place m)} (hS : S ⊆ marked τ) :
    Integrable (fun x => (∏ i ∈ lines S, (√(simplexPoint x i))⁻¹) * ‖coef a τ S x‖)
      (volume.restrict (simplexSet m)) := by
  classical
  have hj := integrable_joint (a := a) (d := deg τ) h.pos (lines S) (deg_le τ)
    (rest_le S) (fun i hi => rest_lt hS hi) h.four
  have h1 := hj.integral_prod_left
  have hae := hj.prod_right_ae
  refine (h1.const_mul (2 ^ (m + 1) * 2 ^ (m + 1))).mono' ?_ ?_
  · refine AEStronglyMeasurable.mul ?_ (measurable_coef S).norm
    have h2 := measurable_point (m := m)
    exact (Finset.measurable_prod _ fun i _ => (h2 i).sqrt.inv).aestronglyMeasurable
  · filter_upwards [ae_open h.pos, hae] with x hx hi
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (norm_nonneg _))]
    exact norm_coef_le h.span h.pos hx hi

/-- The function of the square of the external momentum which multiplies the components on `S`. -/
def part (a : Fin (m + 1) → Fin L → ℤ) (c M : Fin (m + 1) → ℝ)
    (τ : Word m) (S : Finset (Place m)) (ε s : ℝ) : ℂ :=
  ∫ x in simplexSet m, (∏ p ∈ S, (resid a c x p.1 : ℂ)) * coef a τ S x *
    (term a c M ε s x ^ power τ L S)⁻¹

theorem measurable_term (s : ℝ) : Measurable fun x : Fin m → ℝ => term a c M ε s x := by
  have h1 := measurable_least (a := a) (c := c)
  have h2 := measurable_massSq (M := M)
  unfold term
  fun_prop

theorem norm_term_ge (hε : 0 < ε) (s : ℝ) (x : Fin m → ℝ) : ε ≤ ‖term a c M ε s x‖ := by
  have h := Complex.abs_im_le_norm (term a c M ε s x)
  simpa [term, abs_of_pos hε] using h

/-- The residuals on `S` against the inverse square roots. A line which occurs twice contributes
one factor of the uniform bound `B`. -/
theorem resid_prod_le {B : ℝ} (hB : 1 ≤ B) {x : Fin m → ℝ}
    (hb : ∀ i, |resid a c x i| ≤ B) (hx : x ∈ openSimplex m)
    (hx' : x ∈ simplexSet m) (S : Finset (Place m)) : ∏ p ∈ S, |resid a c x p.1| ≤
      B ^ S.card * (√(least a c x) ^ (lines S).card * ∏ i ∈ lines S, (√(simplexPoint x i))⁻¹) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have h1 : ∀ i ∈ lines S, ∏ p ∈ S.filter (fun p => p.1 = i), |resid a c x p.1| ≤
      B ^ (S.filter fun p => p.1 = i).card * (√(least a c x) * (√(simplexPoint x i))⁻¹) := by
    intro i hi
    have hp := point_pos hx i
    have h2 : |resid a c x i| ≤ √(least a c x) * (√(simplexPoint x i))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hp), ← Real.sqrt_sq_eq_abs,
        ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (by have := resid_sq_le (a := a) (c := c) hx' i; linarith)
    have hc : 0 < (S.filter fun p => p.1 = i).card := by
      obtain ⟨p, hp, h⟩ := Finset.mem_image.mp hi
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩
    rw [Finset.prod_congr rfl (g := fun _ => |resid a c x i|) fun p hp => by
      rw [(Finset.mem_filter.mp hp).2], Finset.prod_const]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    rw [hn, pow_succ]
    exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) (hb i) n).trans
      (pow_le_pow_right₀ hB (Nat.le_succ n))) h2 (abs_nonneg _) (by positivity)
  have hmap : ∀ p ∈ S, p.1 ∈ lines S := fun p hp => Finset.mem_image_of_mem _ hp
  rw [← Finset.prod_fiberwise_of_maps_to hmap]
  refine (Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
    h1).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, ← Finset.card_eq_sum_card_fiberwise hmap]

theorem integrable_part (h : Convergent a τ) (hε : 0 < ε) (hl : ∀ x ∈ openSimplex m,
    least a c x ≤ 1) {S : Finset (Place m)} (hS : S ⊆ marked τ) (s : ℝ) :
    Integrable (fun x => (∏ p ∈ S, (resid a c x p.1 : ℂ)) * coef a τ S x *
      (term a c M ε s x ^ power τ L S)⁻¹) (volume.restrict (simplexSet m)) := by
  obtain ⟨B, hB, hb⟩ := resid_bounded h.span c
  refine (((integrable_coef h hS).const_mul (B ^ S.card)).mul_const
    ((ε ^ power τ L S)⁻¹)).mono' ?_ ?_
  · refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ (measurable_coef S)) ?_
    · exact (Finset.measurable_prod _ fun i _ =>
        measurable_ofReal.comp (measurable_resid i.1)).aestronglyMeasurable
    · exact ((measurable_term s).pow_const _).inv.aestronglyMeasurable
  · filter_upwards [ae_open h.pos] with x hx
    have h1 := resid_prod_le hB (hb x hx) hx (open_mem h.pos hx) S
    have h2 : √(least a c x) ^ (lines S).card ≤ 1 :=
      pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (hl x hx))
    have h3 : 0 ≤ ∏ i ∈ lines S, (√(simplexPoint x i))⁻¹ :=
      Finset.prod_nonneg fun _ _ => by positivity
    have h4 : 0 ≤ B ^ S.card := by positivity
    rw [norm_mul, norm_mul, norm_prod, norm_inv, norm_pow, ← mul_assoc (B ^ S.card)]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left h3 h2) h4)) (norm_nonneg _)) (inv_anti₀ (pow_pos hε _)
        (pow_le_pow_left₀ hε.le (norm_term_ge hε s x) _)) (by positivity) (by positivity)

/-- **The value of a word.** -/
theorem word_value (h : Convergent a τ) (hε : 0 < ε) (hl : ∀ x ∈ openSimplex m, least a c x ≤ 1)
    (k : Fin 4 → ℝ) :
    jointEnergyFirstIntegral L (fun ℓ => ∏ i, (letters τ i (momentum (a i) (c i • k) ℓ) *
      (propDenom (M i) ε (momentum (a i) (c i • k) ℓ))⁻¹)) =
    (m.factorial : ℂ) * I ^ L * ∑ S ∈ (marked τ).powerset, (∏ p ∈ S, (k (index τ p) : ℂ)) *
      part a c M τ S ε (Minkowski.dot k k) := by
  rw [feynman h.pos (letters τ) (letters_poly τ) (deg_le τ) hε h.one h.four, mul_assoc]
  congr 1
  rw [integral_congr_ae (g := fun x => I ^ L * ∑ S ∈ (marked τ).powerset,
    (∏ p ∈ S, (k (index τ p) : ℂ)) * ((∏ p ∈ S, (resid a c x p.1 : ℂ)) * coef a τ S x *
      (term a c M ε (Minkowski.dot k k) x ^ power τ L S)⁻¹)) (by
        filter_upwards [ae_open h.pos] with x hx
        exact fixed_word h.span M hε h.degree hx k), integral_const_mul, integral_finsetSum]
  · simp only [integral_const_mul]
    rfl
  · intro S hS
    exact (integrable_part h hε hl (Finset.mem_powerset.mp hS) _).const_mul _

end

end QED.FourLoop.DressedLoop.Spectrum

end
