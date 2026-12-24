/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeLinks
import QED.ChainProof.SetEThreeContour
import QED.ChainProof.SetEThreeFubBound
import QED.ChainProof.SetEThreeFubSwap
import QED.ChainProof.SetEThreeShift
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute convergence of the regulated integrals of set (e)

The regulator times the unsubtracted density of each family of set (e) at `d = 4` is integrable in
all Schwinger parameters jointly, for `0 < mγ < Λ` and `mγ < 2 m`.

* `integrable_schwinger_swap`: under the hypotheses of `integral_schwinger_swap`, the integrand is
  integrable on the product of the two spaces. The integral of its norm is the value of the
  Schwinger integral at the real parts of the denominators.
* `exists_integrable_kern`: the integrand on the contour is absolutely integrable (`contourForm`).
* `FamTable.integrableOn_densThree`: the density of the link of a family is integrable.
* `FamTable.integrableOn_bare`: the same for a bare density. The eight cases are in
  `SetERegIntBare.lean`.
-/

public section

open Complex MeasureTheory
open QED.WickModel (Params)
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEShp (setERegulator)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj QED.ChainProof.SetEFixed
open QED.ChainProof.SetCLink (ctParamsLevel)
open QED.ChainProof.RegLink (regParams regFlavors)

namespace QED.ChainProof.SetEThree

/-! ### Absolute convergence of the exchange -/

private theorem ri_regulator_nonneg {n : ℕ} (ph : Finset (Fin n)) {m mγ Λ : ℝ} (hm : 0 < m)
    (hmγ : 0 < mγ) (hΛ : mγ < Λ) {α : Fin n → ℝ} (hα : α ∈ posT n) :
    0 ≤ setERegulator ph m (mγ, Λ) α := by
  refine Finset.prod_nonneg fun i _ => sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_pos hmγ hm).le ?_ 2) (hα i).le)))
  exact div_le_div_of_nonneg_right hΛ.le hm.le

private theorem ri_inv_le {C : ℝ} {z : ℂ} (h : 0 < z.re ∧ ‖z‖ ≤ C * z.re) :
    z.re⁻¹ ≤ C * ‖z‖⁻¹ := by
  have hz : 0 < ‖z‖ := h.1.trans_le (re_le_norm z)
  rw [← div_eq_mul_inv, inv_le_comm₀ h.1 (by
    have : 0 < C := pos_of_mul_pos_left (hz.trans_le h.2) h.1.le
    positivity), inv_div, div_le_iff₀ (pos_of_mul_pos_left (hz.trans_le h.2) h.1.le), mul_comm]
  exact h.2

private theorem ri_phot {z : ℂ} {a b : ℝ} (ha : 0 < (z + (a : ℂ) ^ 2).re)
    (hb : 0 < (z + (b : ℂ) ^ 2).re) : ‖(z + (a : ℂ) ^ 2)⁻¹ - (z + (b : ℂ) ^ 2)⁻¹‖ =
      |b ^ 2 - a ^ 2| * (‖z + (a : ℂ) ^ 2‖⁻¹ * ‖z + (b : ℂ) ^ 2‖⁻¹) := by
  have hne : ∀ {z : ℂ}, 0 < z.re → z ≠ 0 := fun h h' => by simp [h'] at h
  rw [inv_sub_inv (hne ha) (hne hb), norm_div, norm_mul, div_eq_mul_inv, mul_inv,
    ← Real.norm_eq_abs, ← norm_real]
  congr 2
  push_cast
  ring

/-- **Absolute convergence of the exchange** of the integrals over `x` and over the Schwinger
parameters, under the hypotheses of `integral_schwinger_swap`. -/
theorem integrable_schwinger_swap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {n : ℕ} (ph : Finset (Fin n)) (ν : Fin n → ℕ) (hν : ∀ i, 1 ≤ ν i) (hph : ∀ i ∈ ph, ν i = 1)
    {m mγ Λ : ℝ} (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ < Λ)
    {N : X → ℂ} {D : X → Fin n → ℂ} (hN : Measurable N) (hDm : ∀ i, Measurable fun x => D x i)
    {C : ℝ} (hD : ∀ x, ∀ i ∉ ph, 0 < (D x i).re ∧ ‖D x i‖ ≤ C * (D x i).re)
    (hDph : ∀ x, ∀ i ∈ ph, ∀ s : ℝ, s = mγ / m ∨ s = Λ / m →
      0 < (D x i + (s : ℂ) ^ 2).re ∧ ‖D x i + (s : ℂ) ^ 2‖ ≤ C * (D x i + (s : ℂ) ^ 2).re)
    (hint : Integrable (fun x => N x *
      ((∏ i ∈ ph, ((D x i + ((mγ / m : ℝ) : ℂ) ^ 2)⁻¹ - (D x i + ((Λ / m : ℝ) : ℂ) ^ 2)⁻¹)) *
        ∏ i ∈ phᶜ, (D x i ^ ν i)⁻¹)) μ) :
    Integrable (fun z : X × (Fin n → ℝ) => N z.1 * ((setERegulator ph m (mγ, Λ) z.2 : ℂ) *
      ((∏ i, (z.2 i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (z.2 i : ℂ) * D z.1 i))))
      (μ.prod (volume.restrict (posT n))) := by
  have hre : ∀ x i, ∀ s : ℝ, ((D x i).re : ℂ) + (s : ℂ) ^ 2 = ((D x i + (s : ℂ) ^ 2).re : ℂ) :=
    fun x i s => by rw [add_re, ← ofReal_pow, ofReal_re, ofReal_add]
  have hab : (mγ / m) ^ 2 < (Λ / m) ^ 2 :=
    pow_lt_pow_left₀ (div_lt_div_of_pos_right hΛ hm) (div_pos hmγ hm).le two_ne_zero
  -- the integral of the norm: the same integral at the real parts
  let g : X → (Fin n → ℝ) → ℂ := fun x α => (setERegulator ph m (mγ, Λ) α : ℂ) *
    ((∏ i, (α i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (α i : ℂ) * ((D x i).re : ℂ)))
  let W : X → ℂ := fun x =>
    (∏ i ∈ ph, ((((D x i).re : ℂ) + ((mγ / m : ℝ) : ℂ) ^ 2)⁻¹ -
      (((D x i).re : ℂ) + ((Λ / m : ℝ) : ℂ) ^ 2)⁻¹)) * ∏ i ∈ phᶜ, (((D x i).re : ℂ) ^ ν i)⁻¹
  have hgW : ∀ x, ∫ α in posT n, g x α = (∏ i, ((ν i - 1).factorial : ℂ)) * W x := fun x =>
    integral_schwinger ph ν hν hph m mγ Λ (D := fun i => ((D x i).re : ℂ))
      (fun i h => by simpa using (hD x i h).1)
      (fun i h => by rw [hre, ofReal_re]; exact (hDph x i h _ (.inl rfl)).1)
      (fun i h => by rw [hre, ofReal_re]; exact (hDph x i h _ (.inr rfl)).1)
  have hfac : (∏ i, ((ν i - 1).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hW : ∀ x, W x ≠ 0 := fun x => by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
      (Finset.prod_ne_zero_iff.2 fun i hi => inv_ne_zero (pow_ne_zero _
        (ofReal_ne_zero.2 (hD x i (Finset.mem_compl.1 hi)).1.ne')))
    rw [sub_ne_zero, ne_eq, inv_inj]
    intro h
    have h' : (mγ / m) ^ 2 = (Λ / m) ^ 2 := by exact_mod_cast add_left_cancel h
    exact hab.ne h'
  have hgi : ∀ x, Integrable (g x) (volume.restrict (posT n)) := fun x => by
    by_contra h
    exact mul_ne_zero hfac (hW x) ((hgW x).symm.trans (integral_undef h))
  have hnorm : ∀ x, ∀ α ∈ posT n, ((‖(setERegulator ph m (mγ, Λ) α : ℂ) *
      ((∏ i, (α i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (α i : ℂ) * D x i))‖ : ℝ) : ℂ) = g x α :=
    fun x α hα => by
      have e : (-∑ i, (α i : ℂ) * D x i).re = -∑ i, α i * (D x i).re := by simp
      simp only [g]
      rw [norm_mul, norm_mul, norm_prod, norm_exp, e, norm_real,
        Real.norm_of_nonneg (ri_regulator_nonneg ph hm hmγ hΛ hα)]
      simp only [norm_pow, norm_real, fun i => Real.norm_of_nonneg (hα i).le]
      push_cast
      rfl
  -- comparison with the denominators
  let K : ℝ := (∏ i ∈ ph, C * C) * ∏ i ∈ phᶜ, C ^ ν i
  have hWle : ∀ x, ‖W x‖ ≤ K *
      ‖(∏ i ∈ ph, ((D x i + ((mγ / m : ℝ) : ℂ) ^ 2)⁻¹ - (D x i + ((Λ / m : ℝ) : ℂ) ^ 2)⁻¹)) *
        ∏ i ∈ phᶜ, (D x i ^ ν i)⁻¹‖ := fun x => by
    simp only [W, K, norm_mul, norm_prod]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_)
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun i hi => ?_)
    · have ha := hDph x i hi _ (.inl rfl)
      have hb := hDph x i hi _ (.inr rfl)
      rw [ri_phot ha.1 hb.1, ri_phot (by rw [hre, ofReal_re]; exact ha.1)
        (by rw [hre, ofReal_re]; exact hb.1), hre, hre, norm_real, norm_real,
        Real.norm_of_nonneg ha.1.le, Real.norm_of_nonneg hb.1.le,
        mul_left_comm (C * C)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [mul_mul_mul_comm]
      exact mul_le_mul (ri_inv_le ha) (ri_inv_le hb) (inv_nonneg.2 hb.1.le)
        ((inv_nonneg.2 ha.1.le).trans (ri_inv_le ha))
    · have h := hD x i (Finset.mem_compl.1 hi)
      rw [norm_inv, norm_inv, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg h.1.le,
        ← inv_pow, ← inv_pow, ← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 h.1.le) (ri_inv_le h) _
    · have ha := hDph x i hi _ (.inl rfl)
      exact mul_nonneg (mul_self_nonneg _) (norm_nonneg _)
  have hmeas : Measurable fun z : X × (Fin n → ℝ) => N z.1 *
      ((setERegulator ph m (mγ, Λ) z.2 : ℂ) *
        ((∏ i, (z.2 i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (z.2 i : ℂ) * D z.1 i))) := by
    have h1 : ∀ i, Measurable fun z : X × (Fin n → ℝ) => D z.1 i :=
      fun i => (hDm i).comp measurable_fst
    have h2 : ∀ i, Measurable fun z : X × (Fin n → ℝ) => (z.2 i : ℂ) :=
      fun i => measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd)
    have h3 : Measurable fun z : X × (Fin n → ℝ) => (setERegulator ph m (mγ, Λ) z.2 : ℂ) :=
      measurable_ofReal.comp
        ((QED.ThreeLoopE.SetEShp.measurable_setERegulator ph m (mγ, Λ)).comp measurable_snd)
    refine (hN.comp measurable_fst).mul (h3.mul (.mul ?_ (measurable_exp.comp ?_)))
    · exact Finset.measurable_fun_prod _ fun i _ => (h2 i).pow_const _
    · exact (Finset.measurable_fun_sum _ fun i _ => (h2 i).mul (h1 i)).neg
  have hslice : ∀ x, Integrable (fun α : Fin n → ℝ => (setERegulator ph m (mγ, Λ) α : ℂ) *
      ((∏ i, (α i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (α i : ℂ) * D x i)))
      (volume.restrict (posT n)) := fun x => by
    refine (hgi x).mono ?_ ((ae_restrict_mem (measurableSet_posT n)).mono fun α hα => ?_)
    · have h1 : Measurable fun α : Fin n → ℝ => (setERegulator ph m (mγ, Λ) α : ℂ) :=
        measurable_ofReal.comp (QED.ThreeLoopE.SetEShp.measurable_setERegulator ph m (mγ, Λ))
      exact (h1.mul (by fun_prop)).aestronglyMeasurable
    · rw [← hnorm x α hα, norm_real, norm_norm]
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2
    ⟨.of_forall fun x => (hslice x).const_mul (N x), ?_⟩
  refine (hint.norm.const_mul (‖∏ i, ((ν i - 1).factorial : ℂ)‖ * K)).mono'
    hmeas.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [norm_mul (N x)]
  rw [integral_const_mul]
  have h := (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (posT n))
    (f := fun α => ‖(setERegulator ph m (mγ, Λ) α : ℂ) *
      ((∏ i, (α i : ℂ) ^ (ν i - 1)) * exp (-∑ i, (α i : ℂ) * D x i))‖)).symm.trans
    ((setIntegral_congr_fun (measurableSet_posT n) (hnorm x)).trans (hgW x))
  have h' := congrArg norm h
  rw [norm_mul] at h'
  erw [norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h'
  rw [h']
  calc _ ≤ ‖N x‖ * (‖∏ i, ((ν i - 1).factorial : ℂ)‖ * (K * _)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hWle x) (norm_nonneg _))
          (norm_nonneg _)
    _ = _ := by ring

/-! ### The families -/

/-- **Absolute convergence on the contour**: for each family there are admissible energies for which
the integrand at unit mass, written over its denominators, is integrable. -/
theorem exists_integrable_kern {f : Fin 10} {n : ℕ} {ν : Fin n → ℕ} (T : FamTable f ν)
    (hl : (labelsThree f).all (labelOkT ν) = true) (P₀ : Params) {mγ Λ : ℝ} (hmγ : 0 < mγ)
    (hΛ : mγ < Λ) (hm2 : mγ < 2 * P₀.m) : ∃ β, ShiftThree (mγ / P₀.m) β ∧
      Integrable fun k => kernThree f (nuT ν) (mγ / P₀.m) (Λ / P₀.m)
        (numThree f (fun t => (sgT t : ℂ)) (kkT ν)) (denW f (shiftPt I β k)) := by
  have hm : 0 < P₀.m := by linarith
  -- the coupling plays no role
  let P₁ : Params := { P₀ with e := 1 }
  let Z : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3) :=
    ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩
  obtain ⟨β, hβ, v, hv⟩ := contourForm P₁ f (2 * P₀.m) (3 * P₀.m) (-8 / 5) (3 / 5) mγ Λ
    (by change P₀.m < _; linarith) (by change P₀.m < _; linarith) (by norm_num)
    (by change P₀.m ^ 2 + _ + _ = 0; ring) hmγ hΛ hm2 Z
  refine ⟨β, hβ, ?_⟩
  set z : ℂ := -((P₁.e : ℝ) : ℂ) ^ 7 * ((2 * Real.pi) ^ 12 * (P₁.m : ℂ) ^ 12)⁻¹ * (1 / 48) with hz
  have hz0 : z ≠ 0 := by simp [hz, P₁, hm.ne', Real.pi_ne_zero]
  exact (contourValue_kern f (nuT ν) (div_lt_div_of_pos_right hΛ hm) _ hβ
    (contourValue_mul hv.contour z⁻¹) fun ℓ hℓ =>
      ((congrArg (z⁻¹ * ·) (sum_link_seDiag (ctParamsLevel (regParams P₁ _ _ _ _ mγ Λ)
        (regFlavors P₁ _ _ _ _ mγ Λ) Z 0) hm.ne' f ℓ hℓ)).trans (inv_mul_cancel_left₀ hz0 _)).trans
        (T.unitThree_eq hl _ _ ℓ hℓ)).1

/-- **The regulator times the density of the link of a family is integrable** in all parameters. -/
theorem FamTable.integrableOn_densThree {f : Fin 10} {n : ℕ} {ν : Fin n → ℕ} (T : FamTable f ν)
    (hl : (labelsThree f).all (labelOkT ν) = true) (P₀ : Params) {mγ Λ : ℝ} (hmγ : 0 < mγ)
    (hΛ : mγ < Λ) (hm2 : mγ < 2 * P₀.m) :
    IntegrableOn (fun α => (setERegulator (phT n) P₀.m (mγ, Λ) α : ℂ) *
      densThree f extT (wT ν) (fun t => (sgT t : ℂ)) (kkT ν)
        (gGauss (lineCo f) (extCo f) 4) α) (posT n) := by
  have hm : 0 < P₀.m := by linarith
  obtain ⟨β, hβ, hint⟩ := exists_integrable_kern T hl P₀ hmγ hΛ hm2
  set P := numThree f (fun t => (sgT t : ℂ)) (kkT ν) with hP
  obtain ⟨C, -, hb⟩ := exists_contour_bound f (div_pos hmγ hm) (div_lt_div_of_pos_right hΛ hm) hβ
  have hcD : ∀ i, Continuous fun k => denW f (shiftPt I β k) i := fun i =>
    continuous_iff_continuousAt.2 fun k => (analyticAt_denW f i _).continuousAt.comp
      (continuous_shiftPt I β).continuousAt
  simp only [T.kernThree_eq] at hint
  have h := (integrable_schwinger_swap (phT n) ν T.pos
    (fun i hi => T.phot i (Finset.mem_filter.1 hi).2) hm hmγ hΛ
    (N := fun k => MvPolynomial.eval (denW f (shiftPt I β k)) P)
    (D := fun k i => denW f (shiftPt I β k) (i.castLE T.le_nine)) (C := C)
    ((MvPolynomial.continuous_eval P).comp (continuous_pi hcD)).measurable
    (fun i => (hcD _).measurable) (fun k i hi => (hb k).1 _ ((T.mass _).2
      ⟨not_lt.1 fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), i.2⟩))
    (fun k i hi s hs => (hb k).2 ⟨i.val, (Finset.mem_filter.1 hi).2⟩ s hs) hint).integral_prod_right
  have hπ : (Real.pi : ℂ) ^ 6 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  refine IntegrableOn.congr_fun (h.const_mul (((Real.pi : ℂ) ^ 6)⁻¹ * facT ν)) (fun α hα => ?_)
    (measurableSet_posT n)
  have e : ∫ k, MvPolynomial.eval (denW f (shiftPt I β k)) P *
      ((setERegulator (phT n) P₀.m (mγ, Λ) α : ℂ) * ((∏ i, (α i : ℂ) ^ (ν i - 1)) *
        exp (-∑ i, (α i : ℂ) * denW f (shiftPt I β k) (i.castLE T.le_nine)))) =
      (setERegulator (phT n) P₀.m (mγ, Λ) α : ℂ) * ((∏ i, (α i : ℂ) ^ (ν i - 1)) *
        ((labelsThree f).map fun t => QED.Algebra.IBPCert.Poly.eval 4 t.2 * (sgT t.1 : ℂ) *
          gInsPow (kkT ν t.1) (gaussMom f) (extT α)).sum) := by
    rw [← integral_numThree f (fun t => (sgT t : ℂ)) (kkT ν) (T.extT_mem hα),
      ← integral_shift_gauss f (T.extT_mem hα) _ β, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [T.sum_lines, hP]
    ring
  have e2 := densThree_gaussMom f (ext := extT) (wT ν) (fun t => (sgT t : ℂ)) (kkT ν)
    (T.extT_mem hα)
  rw [densThree, wT] at e2
  simp only
  rw [e]
  rw [(eq_inv_mul_iff_mul_eq₀ hπ).2 e2.symm]
  ring

/-- **Integrability of a bare density** `B`, if the density of the link is `r * B`. -/
theorem FamTable.integrableOn_bare {f : Fin 10} {n : ℕ} {ν : Fin n → ℕ} (T : FamTable f ν)
    (hl : (labelsThree f).all (labelOkT ν) = true) {B : (Fin n → ℝ) → ℂ} {r : ℂ} (hr : r ≠ 0)
    (hB : ∀ α ∈ posT n, densThree f extT (wT ν) (fun t => (sgT t : ℂ)) (kkT ν)
      (gGauss (lineCo f) (extCo f) 4) α = r * B α) (P₀ : Params) {mγ Λ : ℝ} (hmγ : 0 < mγ)
    (hΛ : mγ < Λ) (hm2 : mγ < 2 * P₀.m) :
    IntegrableOn (fun α => (setERegulator (phT n) P₀.m (mγ, Λ) α : ℂ) * B α) (posT n) :=
  IntegrableOn.congr_fun ((T.integrableOn_densThree hl P₀ hmγ hΛ hm2).const_mul r⁻¹)
    (fun α hα => by simp only [hB α hα]; field_simp) (measurableSet_posT n)

end QED.ChainProof.SetEThree

end
