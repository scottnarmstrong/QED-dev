/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetERegInt
public import QED.ChainProof.SetEThreeCont
public import QED.ChainProof.SetEThreeFamily
import QED.ChainProof.SetEThreeContour
import QED.ChainProof.SetEThreeFubBound
import QED.ChainProof.SetEThreeFubSwap
import QED.ChainProof.SetEThreeShift
import Mathlib.Analysis.Analytic.Polynomial

/-!
# From a contour value to Schwinger parameters, with some loops Gaussian

`kernCt` is the integrand `kernThree` of a three-loop family in which only the photons of a set `ph`
are regulated lines and the others carry the factor `exp (-k²)`, that is, Schwinger parameter `1`.
The one- and two-loop factors of the counterterm density are of this form.

* `contourValue_kernCt`: a contour value represented by `kernCt` is its integral on the contour.
* `CtTab`: the table of the lines that carry a parameter.
* `CtTab.swap`: joint integrability against the regulator, and the exchange of the momentum and the
  parameter integrals.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEShp (setERegulator)
open QED.ChainProof.SetECtNumLink QED.ChainProof.SetECtProj

namespace QED.ChainProof.SetEThree

/-- The line of a photon. -/
def phLine (c : Fin 3) : Fin 9 := c.castLE (by decide)

/-- The numerator `P` over the electron denominators, with the photons of `ph` regulated and the
others Gaussian. -/
noncomputable def kernCt (f : Fin 10) (ph : Finset (Fin 3)) (ν : Fin 9 → ℕ) (lam Lam : ℝ)
    (P : MvPolynomial (Fin 9) ℂ) (D : Fin 9 → ℂ) : ℂ :=
  MvPolynomial.eval D P * exp (-∑ c ∈ phᶜ, D (phLine c)) *
    ((∏ c ∈ ph, ((D (phLine c) + (lam : ℂ) ^ 2)⁻¹ - (D (phLine c) + (Lam : ℂ) ^ 2)⁻¹)) *
      ∏ i with seTraceMassSq f i = 1, (D i ^ ν i)⁻¹)

/-- **The contour value of a function represented by `kernCt`.** -/
theorem contourValue_kernCt (f : Fin 10) (ph : Finset (Fin 3)) (ν : Fin 9 → ℕ) {lam Lam : ℝ}
    (hLam : lam < Lam) (P : MvPolynomial (Fin 9) ℂ) {β : Fin 3 → ℝ} (hβ : ShiftThree lam β)
    {R : (Fin 3 → Fin 4 → ℝ) → ℂ} {v : ℂ} (h : ContourValue β R v)
    (hR : ∀ ℓ, (∀ i, denW f (fun s => cx (ℓ s)) i ≠ 0) →
      R ℓ = kernCt f ph ν lam Lam P (denW f fun s => cx (ℓ s))) :
    Integrable (fun k => kernCt f ph ν lam Lam P (denW f (shiftPt I β k))) ∧
      v = I ^ 3 * ∫ k, kernCt f ph ν lam Lam P (denW f (shiftPt I β k)) := by
  obtain ⟨F, hF, hFR, hint, rfl⟩ := h
  have hae : (fun ℓ => F (shiftPt I β ℓ)) =ᵐ[volume]
      fun ℓ => kernCt f ph ν lam Lam P (denW f (shiftPt I β ℓ)) := by
    filter_upwards [ae_energy_ne_zero, ae_massless_ne_zero f fun s => (hβ.1 s).1] with ℓ hℓ h0
    obtain ⟨δ, hδ, hD⟩ := ProjLines.den_ne_zero_strip (gap_linesThree f hLam hβ) ℓ
    have hel : ∀ a : ℂ, |a.re| < δ → ∀ i, seTraceMassSq f i = 1 →
        denW f (shiftPt a β ℓ) i ≠ 0 := fun a ha i hi => by
      simpa [den_linesThree, hi] using hD a ha (⟨i, .inr hi⟩, false)
    have hph : ∀ a : ℂ, |a.re| < δ → ∀ (c : Fin 3) (b : Bool), denW f (shiftPt a β ℓ)
        (phLine c) + ((if b then Lam else lam : ℝ) : ℂ) ^ 2 ≠ 0 := fun a ha c b => by
      have hc : seTraceMassSq f (phLine c) ≠ 1 := by
        rw [phLine, (coeffs_photon f c 0).2]; decide
      simpa only [den_linesThree, hc, ite_false] using hD a ha (⟨phLine c, .inl c.2⟩, b)
    refine continuation_unique (G := fun w => kernCt f ph ν lam Lam P (denW f w))
      (hF ℓ) ⟨δ, hδ, fun a ha => ?_⟩ ?_
    · refine .mul (.mul ?_ ?_) (.mul ?_ ?_)
      · exact AnalyticAt.aeval_mvPolynomial (f := fun w i => denW f w i)
          (fun i => analyticAt_denW f i _) P
      · exact (Finset.analyticAt_fun_sum _ fun c _ => analyticAt_denW f _ _).neg.cexp
      · exact Finset.analyticAt_fun_prod _ fun c _ =>
          (((analyticAt_denW f _ _).add analyticAt_const).inv (hph a ha c false)).sub
            (((analyticAt_denW f _ _).add analyticAt_const).inv (hph a ha c true))
      · exact Finset.analyticAt_fun_prod _ fun i hi => ((analyticAt_denW f i _).pow _).inv
          (pow_ne_zero _ (hel a ha i (Finset.mem_filter.1 hi).2))
    · have hev : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < δ := nhdsWithin_le_nhds
        ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ))
      filter_upwards [hFR ℓ hℓ, eventually_all.2 fun i => eventually_imp_distrib_left.2 (h0 i),
        hev] with a h1 h2 h3
      have h4 := hel a (by simpa using h3)
      rw [h1, hR _ fun i => ?_, shiftPt_ofReal]
      · rfl
      · by_cases hi : seTraceMassSq f i = 1
        · have := h4 i hi
          rwa [shiftPt_ofReal] at this
        · exact h2 i hi
  exact ⟨hint.congr hae, by rw [integral_congr_ae hae]⟩

/-! ### The lines with a parameter -/

/-- **The table of a factor**: `n` parameters, on the lines `pos j`; the lines of the photons of
`ph`, with power `1`, and all the massive lines with a positive power. -/
structure CtTab (f : Fin 10) (ph : Finset (Fin 3)) (ν : Fin 9 → ℕ) {n : ℕ} (pos : Fin n → Fin 9) :
    Prop where
  inj : Function.Injective pos
  one_le : ∀ j, 1 ≤ ν (pos j)
  phot : ∀ j, (pos j).val < 3 → ν (pos j) = 1
  image_phot : (Finset.univ.filter fun j => (pos j).val < 3).image pos = ph.image phLine
  image_mass : (Finset.univ.filter fun j => ¬ (pos j).val < 3).image pos =
    Finset.univ.filter fun i => seTraceMassSq f i = 1 ∧ ν i ≠ 0

/-- The parameters of the nine lines: `1` on the Gaussian photons. -/
def extCt (ph : Finset (Fin 3)) {n : ℕ} (pos : Fin n → Fin 9) (α : Fin n → ℝ) (i : Fin 9) : ℝ :=
  (∑ c ∈ phᶜ, if phLine c = i then 1 else 0) + ∑ j, if pos j = i then α j else 0

theorem sum_extCt (ph : Finset (Fin 3)) {n : ℕ} (pos : Fin n → Fin 9) (α : Fin n → ℝ)
    (D : Fin 9 → ℂ) : ∑ i, (extCt ph pos α i : ℂ) * D i =
      ∑ c ∈ phᶜ, D (phLine c) + ∑ j, (α j : ℂ) * D (pos j) := by
  simp only [extCt, ofReal_add, ofReal_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [apply_ite ((↑) : ℝ → ℂ)]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [apply_ite ((↑) : ℝ → ℂ)]

namespace CtTab

variable {f : Fin 10} {ph : Finset (Fin 3)} {ν : Fin 9 → ℕ} {n : ℕ} {pos : Fin n → Fin 9}

theorem extCt_mem (T : CtTab f ph ν pos) {α : Fin n → ℝ} (hα : α ∈ posT n) :
    extCt ph pos α ∈ gaussDom := by
  have h1 : ∀ i, 0 ≤ ∑ c ∈ phᶜ, if phLine c = i then (1 : ℝ) else 0 := fun i =>
    Finset.sum_nonneg fun c _ => by split_ifs <;> norm_num
  have h2 : ∀ i j, 0 ≤ if pos j = i then α j else 0 := fun i j => by
    split_ifs
    exacts [(hα j).le, le_rfl]
  refine mem_gaussDom (fun i => add_nonneg (h1 i) (Finset.sum_nonneg fun j _ => h2 i j))
    fun c => ?_
  by_cases hc : c ∈ ph
  · have h3 : phLine c ∈ ph.image phLine := Finset.mem_image_of_mem _ hc
    rw [← T.image_phot] at h3
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h3
    exact add_pos_of_nonneg_of_pos (h1 _) (Finset.sum_pos' (fun j _ => h2 _ j)
      ⟨j, Finset.mem_univ j, by simpa [show pos j = Fin.castLE (by decide) c from hj] using hα j⟩)
  · exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun c _ => by split_ifs <;> norm_num)
      ⟨c, Finset.mem_compl.2 hc, by simp [phLine]⟩) (Finset.sum_nonneg fun j _ => h2 _ j)

/-- `kernCt` over the lines of the table. -/
theorem kernCt_eq (T : CtTab f ph ν pos) (lam Lam : ℝ) (P : MvPolynomial (Fin 9) ℂ)
    (D : Fin 9 → ℂ) : kernCt f ph ν lam Lam P D =
      MvPolynomial.eval D P * exp (-∑ c ∈ phᶜ, D (phLine c)) *
        ((∏ j ∈ Finset.univ.filter fun j => (pos j).val < 3,
          ((D (pos j) + (lam : ℂ) ^ 2)⁻¹ - (D (pos j) + (Lam : ℂ) ^ 2)⁻¹)) *
            ∏ j ∈ (Finset.univ.filter fun j => (pos j).val < 3)ᶜ, (D (pos j) ^ ν (pos j))⁻¹) := by
  have hp : Function.Injective phLine := Fin.castLE_injective (by decide)
  rw [kernCt, ← Finset.prod_image (g := phLine) (s := ph)
    (f := fun i => (D i + (lam : ℂ) ^ 2)⁻¹ - (D i + (Lam : ℂ) ^ 2)⁻¹) hp.injOn, ← T.image_phot,
    Finset.prod_image T.inj.injOn, Finset.compl_filter,
    ← Finset.prod_image (g := pos) (f := fun i => (D i ^ ν i)⁻¹) T.inj.injOn, T.image_mass]
  congr 2
  refine (Finset.prod_subset (fun i hi => ?_) fun i hi hi' => ?_).symm
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2.1⟩
  · have h : ν i = 0 := by
      by_contra h
      exact hi' (Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2, h⟩)
    rw [h, pow_zero, inv_one]

/-- **The exchange of the integrals**: the density in the parameters is integrable against the
regulator, and its integral is the integral over the contour. -/
theorem swap (T : CtTab f ph ν pos) {m mγ Λ : ℝ} (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ < Λ)
    {β : Fin 3 → ℝ} (hβ : ShiftThree (mγ / m) β) (P : MvPolynomial (Fin 9) ℂ)
    (hint : Integrable fun k => kernCt f ph ν (mγ / m) (Λ / m) P (denW f (shiftPt I β k))) :
    IntegrableOn (fun α => (setERegulator (Finset.univ.filter fun j => (pos j).val < 3) m (mγ, Λ) α
        : ℂ) * ((∏ j, (α j : ℂ) ^ (ν (pos j) - 1)) * ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) P *
          exp (-∑ i, (extCt ph pos α i : ℂ) * wickDen f ℓ i))) (posT n) ∧
      (∏ j, ((ν (pos j) - 1).factorial : ℂ)) *
          ∫ k, kernCt f ph ν (mγ / m) (Λ / m) P (denW f (shiftPt I β k)) =
        ∫ α in posT n, (setERegulator (Finset.univ.filter fun j => (pos j).val < 3) m (mγ, Λ) α
          : ℂ) * ((∏ j, (α j : ℂ) ^ (ν (pos j) - 1)) * ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) P *
            exp (-∑ i, (extCt ph pos α i : ℂ) * wickDen f ℓ i)) := by
  obtain ⟨C, -, hb⟩ := exists_contour_bound f (div_pos hmγ hm) (div_lt_div_of_pos_right hΛ hm) hβ
  have hcD : ∀ i, Continuous fun k => denW f (shiftPt I β k) i := fun i =>
    continuous_iff_continuousAt.2 fun k => (analyticAt_denW f i _).continuousAt.comp
      (continuous_shiftPt I β).continuousAt
  simp only [T.kernCt_eq] at hint ⊢
  have hN : Measurable fun k => MvPolynomial.eval (denW f (shiftPt I β k)) P *
      exp (-∑ c ∈ phᶜ, denW f (shiftPt I β k) (phLine c)) :=
    (((MvPolynomial.continuous_eval P).comp (continuous_pi hcD)).mul
      (continuous_exp.comp (continuous_finsetSum _ fun c _ => hcD _).neg)).measurable
  have hD : ∀ k, ∀ j ∉ Finset.univ.filter fun j => (pos j).val < 3,
      0 < (denW f (shiftPt I β k) (pos j)).re ∧
        ‖denW f (shiftPt I β k) (pos j)‖ ≤ C * (denW f (shiftPt I β k) (pos j)).re := by
    intro k j hj
    have h : pos j ∈ (Finset.univ.filter fun j => ¬ (pos j).val < 3).image pos :=
      Finset.mem_image_of_mem _ (by simpa using hj)
    rw [T.image_mass] at h
    exact (hb k).1 _ (Finset.mem_filter.1 h).2.1
  have hDph : ∀ k, ∀ j ∈ Finset.univ.filter fun j => (pos j).val < 3, ∀ s : ℝ,
      s = mγ / m ∨ s = Λ / m → 0 < (denW f (shiftPt I β k) (pos j) + (s : ℂ) ^ 2).re ∧
        ‖denW f (shiftPt I β k) (pos j) + (s : ℂ) ^ 2‖ ≤
          C * (denW f (shiftPt I β k) (pos j) + (s : ℂ) ^ 2).re := fun k j hj s hs =>
    (hb k).2 ⟨(pos j).val, (Finset.mem_filter.1 hj).2⟩ s hs
  have e : ∀ α ∈ posT n, ∫ k, MvPolynomial.eval (denW f (shiftPt I β k)) P *
      exp (-∑ c ∈ phᶜ, denW f (shiftPt I β k) (phLine c)) *
        exp (-∑ j, (α j : ℂ) * denW f (shiftPt I β k) (pos j)) =
      ∫ ℓ, MvPolynomial.eval (wickDen f ℓ) P *
        exp (-∑ i, (extCt ph pos α i : ℂ) * wickDen f ℓ i) := fun α hα => by
    rw [← integral_shift_gauss f (T.extCt_mem hα) P β]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [sum_extCt]
    rw [neg_add, exp_add, mul_assoc]
  constructor
  · have h := (integrable_schwinger_swap _ (fun j => ν (pos j)) T.one_le
      (fun j hj => T.phot j (Finset.mem_filter.1 hj).2) hm hmγ hΛ hN (fun j => (hcD _).measurable)
        hD hDph hint).integral_prod_right
    refine IntegrableOn.congr_fun h (fun α hα => ?_) (measurableSet_posT n)
    simp only
    rw [← e α hα, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun k => by ring)
  · refine (integral_schwinger_swap _ (fun j => ν (pos j)) T.one_le
      (fun j hj => T.phot j (Finset.mem_filter.1 hj).2) hm hmγ hΛ hN (fun j => (hcD _).measurable)
        hD hDph hint).trans ?_
    exact setIntegral_congr_fun (measurableSet_posT n) fun α hα => by rw [← e α hα]

end CtTab

end QED.ChainProof.SetEThree

end
