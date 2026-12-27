/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussRep
public import QED.DimReg.GaussCoord
public import QED.DimReg.ValSlope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Densities with numerators that depend on a parameter

The constants `m h + r h t` of the variables and the squared external momentum `s + σ t` depend
linearly on a parameter `t`.

* `GaussForm.exists_repP`: the iterated derivatives of `gauss` have the common form of
  `GaussForm.exists_rep` with polynomials whose coefficients are polynomials in `t`;
* `GaussForm.slope_dens`: if the densities without numerators have the property `DilVal.Slope`,
  then so do all densities.
-/

@[expose] public section

open Matrix Set MvPolynomial QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop

namespace QED.DimReg.GaussForm

variable {L K N : ℕ} (E : GaussForm L K) (r : Fin K → ℝ) (d s σ : ℝ)

/-- The form with the constants `m h + r h t`. -/
def aff (t : ℝ) : GaussForm L K := ⟨E.B, fun h => E.m h + r h * t⟩

theorem polyU_aff (t : ℝ) : (E.aff r t).polyU = E.polyU := rfl

theorem m_aff (t : ℝ) (h : Fin K) : (E.aff r t).m h = E.m h + r h * t := rfl

theorem polyV_aff (t : ℝ) : (E.aff r t).polyV = E.polyV := rfl

/-- The value of the parameter in the coefficients. -/
noncomputable def evT (t : ℝ) :
    MvPolynomial (Fin K) (Polynomial ℝ) →+* MvPolynomial (Fin K) ℝ :=
  MvPolynomial.map (Polynomial.evalRingHom t)

/-- A polynomial as one with coefficients that do not depend on the parameter. -/
noncomputable def cst (q : MvPolynomial (Fin K) ℝ) : MvPolynomial (Fin K) (Polynomial ℝ) :=
  MvPolynomial.map Polynomial.C q

theorem evT_cst (t : ℝ) (q : MvPolynomial (Fin K) ℝ) : evT t (cst q) = q := by
  rw [evT, cst, MvPolynomial.map_map]
  have : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext; simp
  rw [this, MvPolynomial.map_id]

theorem evT_C (t : ℝ) (p : Polynomial ℝ) : evT (K := K) t (C p) = C (p.eval t) := by
  simp [evT]

theorem evT_pderiv (t : ℝ) (b : Fin K) (q : MvPolynomial (Fin K) (Polynomial ℝ)) :
    evT t (pderiv b q) = pderiv b (evT t q) := (pderiv_map).symm

/-- A linear polynomial in the parameter. -/
noncomputable def lin (a b : ℝ) : Polynomial ℝ := Polynomial.C a + Polynomial.C b * Polynomial.X

theorem eval_lin (a b t : ℝ) : (lin a b).eval t = a + b * t := by simp [lin]

/-- The terms of minus the derivative of one term, with the parameter. -/
noncomputable def dTermP (b : Fin K) (t : MvPolynomial (Fin K) (Polynomial ℝ) × ℕ) :
    List (MvPolynomial (Fin K) (Polynomial ℝ) × ℕ) :=
  [(-pderiv b t.1 + C (lin (E.m b) (r b)) * t.1, t.2),
    (t.1 * (cst (C (d / 2 + t.2) * pderiv b E.polyU) + C (lin s σ) * cst (pderiv b E.polyV)),
      t.2 + 1),
    (C (-lin s σ) * (t.1 * cst E.polyV * cst (pderiv b E.polyU)), t.2 + 2)]

theorem map_dTermP (b : Fin K) (u : ℝ) (t : MvPolynomial (Fin K) (Polynomial ℝ) × ℕ) :
    (E.dTermP r d s σ b t).map (Prod.map (evT u) id) =
      (E.aff r u).dTerm d (s + σ * u) b (evT u t.1, t.2) := by
  simp only [dTermP, dTerm, List.map_cons, List.map_nil, Prod.map_apply, id, map_add, map_mul,
    map_neg, evT_cst, evT_C, evT_pderiv, eval_lin, polyU_aff, polyV_aff, m_aff]

variable {E r d s σ}

/-- **The iterated derivatives with a parameter.** -/
theorem exists_repP (hE : ∀ h, (E.B h).IsSymm) (k : Fin K → ℕ) :
    ∃ l : List (MvPolynomial (Fin K) (Polynomial ℝ) × ℕ), ∀ u y, 0 < eval y E.polyU →
      insPow k (fun y => ((E.aff r u).gauss d (s + σ * u) y : ℂ)) y =
        (E.aff r u).rep d (s + σ * u) (l.map (Prod.map (evT u) id)) y := by
  refine insPow_induction (ι := ℝ) (p := fun _ f =>
    ∃ l : List (MvPolynomial (Fin K) (Polynomial ℝ) × ℕ), ∀ u y, 0 < eval y E.polyU →
      f u y = (E.aff r u).rep d (s + σ * u) (l.map (Prod.map (evT u) id)) y)
    (f := fun u y => ((E.aff r u).gauss d (s + σ * u) y : ℂ)) (fun _ b f ⟨l, h1⟩ => ?_)
    ⟨[(1, 0)], fun u y hy => ?_⟩ k
  · refine ⟨l.flatMap (E.dTermP r d s σ b), fun u y hy => ?_⟩
    have hO : IsOpen {y : Fin K → ℝ | 0 < eval y E.polyU} :=
      isOpen_lt continuous_const (MvPolynomial.continuous_eval _)
    refine (Smooth.ins_congr hO (fun y hy => h1 u y hy) b hy).trans ?_
    have h2 := (E.aff r u).hasDerivAt_rep (d := d) (s := s + σ * u)
      (l.map (Prod.map (evT u) id)) b (y := y) hy
    rw [ins, h2.ofReal_comp.deriv]
    have h3 : (l.map (Prod.map (evT u) id)).flatMap ((E.aff r u).dTerm d (s + σ * u) b) =
        (l.flatMap (E.dTermP r d s σ b)).map (Prod.map (evT u) id) := by
      rw [List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr fun t _ => (E.map_dTermP r d s σ b u t).symm
    rw [h3]
    push_cast
    ring
  · rw [(E.aff r u).gauss_eq_rep d _ hE hy]
    simp

/-- The value of a polynomial with the parameter as a sum over the monomials. -/
theorem eval_evT (t : ℝ) (y : Fin K → ℝ) (q : MvPolynomial (Fin K) (Polynomial ℝ)) :
    eval y (evT t q) = ∑ α ∈ q.support, (q.coeff α).eval t * ∏ b, y b ^ α b := by
  rw [evT, eval_map, eval₂_eq']
  rfl

/-- The density without numerators, with the parameter: the powers `n i` of the lines and the
dimension `d`. -/
noncomputable def schwP (E : GaussForm L K) (r : Fin K → ℝ) (g : Fin N ↪ Fin K) (s σ : ℝ)
    (n : Fin N → ℤ) (d t : ℝ) (x : Fin N → ℝ) : ℂ :=
  (((∏ i, x i ^ (n i - 1)) * eval (mellinZeroExtend g x) E.polyU ^ (-(d / 2)) *
    (E.aff r t).expo (s + σ * t) (mellinZeroExtend g x) : ℝ) : ℂ)

open Classical in
/-- **All densities have differentiable values** if those without numerators have. -/
theorem slope_dens {g : Fin N ↪ Fin K} (hE : ∀ h, (E.B h).IsSymm)
    (hU : ∀ x ∈ orth (Fin N), 0 < eval (mellinZeroExtend g x) E.polyU) {t₀ : ℝ}
    (h : ∀ (n : Fin N → ℤ) (a : ℕ), (∀ i, 1 ≤ n i) →
      Slope (E.schwP r g s σ n (d + 2 * a)) t₀)
    {n : Fin K → ℤ} {k : Fin K → ℕ} (hk : Lift g n k) :
    Slope (fun t => (E.aff r t).dens g d (s + σ * t) n k) t₀ := by
  obtain ⟨l, hl⟩ := exists_repP (r := r) (d := d) (s := s) (σ := σ) hE k
  -- one monomial of one term
  let T (a : ℕ) (α : Fin K →₀ ℕ) (t : ℝ) (x : Fin N → ℝ) : ℂ :=
    if ∀ b ∉ range g, α b = 0 then (∏ i, (Complex.Gamma (n (g i) + k (g i)))⁻¹) *
      E.schwP r g s σ (fun i => n (g i) + k (g i) + α (g i)) (d + 2 * a) t x else 0
  have hT (a : ℕ) (α : Fin K →₀ ℕ) : Slope (T a α) t₀ := by
    by_cases hα : ∀ b ∉ range g, α b = 0
    · simp only [T, ite_eq_left hα]
      refine Slope.mul (hasDerivAt_const _ _) (h _ a fun i => ?_)
      have := hk.one_le i
      omega
    · simp only [T, ite_eq_right hα]
      exact Slope.zero
  have hc (p : Polynomial ℝ) : HasDerivAt (fun t : ℝ => ((p.eval t : ℝ) : ℂ))
      ((p.derivative.eval t₀ : ℝ) : ℂ) t₀ := (p.hasDerivAt t₀).ofReal_comp
  refine (Slope.list_sum l (D := fun q t x => ∑ α ∈ q.1.support,
    (((q.1.coeff α).eval t : ℝ) : ℂ) * T q.2 α t x) fun q _ => Slope.finset_sum _ fun α _ =>
      Slope.mul (hc _) (hT q.2 α)).congr (Filter.Eventually.of_forall fun t x hx => ?_)
  have hx0 := mem_orth.1 hx
  -- the monomials on the lines
  have h1 (α : Fin K →₀ ℕ) : ∏ b, mellinZeroExtend g x b ^ α b =
      if ∀ b ∉ range g, α b = 0 then ∏ i, x i ^ α (g i) else 0 :=
    prod_pow_mellinZeroExtend g x fun b => α b
  have h2 (a : ℕ) (α : Fin K →₀ ℕ) : T a α t x =
      (∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1) * (Complex.Gamma (n (g i) + k (g i)))⁻¹) *
        (((∏ b, mellinZeroExtend g x b ^ α b) *
          eval (mellinZeroExtend g x) E.polyU ^ (-(d / 2) - a) *
            (E.aff r t).expo (s + σ * t) (mellinZeroExtend g x) : ℝ) : ℂ) := by
    rw [h1]
    by_cases hα : ∀ b ∉ range g, α b = 0
    · simp only [T, ite_eq_left hα, schwP]
      have h3 (i : Fin N) : x i ^ (n (g i) + k (g i) + α (g i) - 1) =
          x i ^ (n (g i) + k (g i) - 1) * x i ^ α (g i) := by
        rw [← zpow_natCast, ← zpow_add₀ (hx0 i).ne']
        congr 1
        ring
      rw [show -((d + 2 * (a : ℝ)) / 2) = -(d / 2) - a by ring]
      simp only [h3, Finset.prod_mul_distrib]
      push_cast
      ring
    · simp only [T, ite_eq_right hα]
      simp
  rw [dens, hl t _ (hU x hx), rep, List.map_map]
  simp only [h2]
  have h4 (q : MvPolynomial (Fin K) (Polynomial ℝ) × ℕ) : ∑ α ∈ q.1.support,
      (((q.1.coeff α).eval t : ℝ) : ℂ) *
        ((∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1) * (Complex.Gamma (n (g i) + k (g i)))⁻¹) *
          (((∏ b, mellinZeroExtend g x b ^ α b) *
            eval (mellinZeroExtend g x) E.polyU ^ (-(d / 2) - q.2) *
              (E.aff r t).expo (s + σ * t) (mellinZeroExtend g x) : ℝ) : ℂ)) =
      (∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1) * (Complex.Gamma (n (g i) + k (g i)))⁻¹) *
        ((eval (mellinZeroExtend g x) (evT t q.1) *
          eval (mellinZeroExtend g x) E.polyU ^ (-(d / 2) - q.2) *
            (E.aff r t).expo (s + σ * t) (mellinZeroExtend g x) : ℝ) : ℂ) := by
    rw [eval_evT, Finset.sum_mul, Finset.sum_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    push_cast
    ring
  simp only [h4]
  rw [List.sum_map_mul_left]
  congr 1
  rw [← List.sum_map_mul_right]
  have h5 (l : List ℝ) : ((l.sum : ℝ) : ℂ) = (l.map fun z : ℝ => (z : ℂ)).sum := by
    induction l with
    | nil => simp
    | cons z l ih => simp [ih]
  rw [h5, List.map_map]
  rfl

end QED.DimReg.GaussForm
