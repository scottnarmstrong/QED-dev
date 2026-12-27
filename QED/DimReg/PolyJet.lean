/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.SchwingerJetAvg
public import QED.DimReg.GaussRep
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Iterated derivatives of `U ^ (-d/2) exp (-t Φ/U)` for real polynomials

`U` and `Φ` are polynomials with real coefficients. The iterated derivatives of the functions
`U ^ (-d/2) exp (-t Φ/U)` (index `some t`) and of `Γ(d/2) (U + Φ) ^ (-d/2)` (index `none`) are
given by the same list of terms (`exists_rep`). `insPow_none` writes the derivatives of the second
function by symbols. For integer coefficients this is `FacetFamily.Split.Jet.Rep`.
-/

@[expose] public section

open MvPolynomial Set QED.DimReg.F3cJet

namespace QED.DimReg.PolyJet

variable {K : ℕ} (U Φ : MvPolynomial (Fin K) ℝ) (d : ℝ)

/-- The domain `U > 0`, `U + Φ > 0`. -/
def dom : Set (Fin K → ℝ) := {y | 0 < eval y U ∧ 0 < eval y U + eval y Φ}

theorem isOpen_dom : IsOpen (dom U Φ) := by
  have h (P : MvPolynomial (Fin K) ℝ) : Continuous fun y : Fin K → ℝ => eval y P :=
    MvPolynomial.continuous_eval P
  exact (isOpen_lt continuous_const (h _)).inter (isOpen_lt continuous_const ((h _).add (h _)))

/-- The factor of a term with the numbers `a` and `j`. -/
noncomputable def factor (a j : ℕ) (y : Fin K → ℝ) : Option ℝ → ℝ
  | some t => eval y U ^ (-(d / 2) - a) * t ^ j * Real.exp (-(t * eval y Φ / eval y U))
  | none => Real.Gamma (d / 2 + j) * eval y U ^ ((j : ℝ) - a) *
      (eval y U + eval y Φ) ^ (-(d / 2 + j))

/-- **The sum of the terms** `(q, a, j)`. -/
noncomputable def rep (l : List (MvPolynomial (Fin K) ℝ × ℕ × ℕ)) (s : Option ℝ)
    (y : Fin K → ℝ) : ℝ :=
  (l.map fun p => eval y p.1 * factor U Φ d p.2.1 p.2.2 y s).sum

/-- The terms of minus the derivative of one term. -/
noncomputable def dTerm (b : Fin K) (p : MvPolynomial (Fin K) ℝ × ℕ × ℕ) :
    List (MvPolynomial (Fin K) ℝ × ℕ × ℕ) :=
  [(-pderiv b p.1, p.2.1, p.2.2), (C (d / 2 + p.2.1) * p.1 * pderiv b U, p.2.1 + 1, p.2.2),
    (p.1 * pderiv b Φ, p.2.1 + 1, p.2.2 + 1), (-(p.1 * Φ * pderiv b U), p.2.1 + 2, p.2.2 + 1)]

/-- The function `U ^ (-d/2) exp (-t Φ/U)`, and `Γ(d/2) (U + Φ) ^ (-d/2)` for the index `none`. -/
noncomputable def gaussO (s : Option ℝ) (y : Fin K → ℝ) : ℂ :=
  (rep U Φ d [(1, 0, 0)] s y : ℂ)

variable {U Φ d}

theorem hasDerivAt_term (h0 : 0 < d) (p : MvPolynomial (Fin K) ℝ × ℕ × ℕ) (b : Fin K)
    (s : Option ℝ) {y : Fin K → ℝ} (hy : y ∈ dom U Φ) :
    HasDerivAt (fun r => eval (Function.update y b r) p.1 *
      factor U Φ d p.2.1 p.2.2 (Function.update y b r) s)
      (-rep U Φ d (dTerm U Φ d b p) s y) (y b) := by
  obtain ⟨q, a, j⟩ := p
  have hQ := hasDerivAt_eval_update_real q y b
  have hU := hasDerivAt_eval_update_real U y b
  have hΦ := hasDerivAt_eval_update_real Φ y b
  have e := Function.update_eq_self b y
  have hu := hy.1
  have hp := hy.2
  have hu' : eval (Function.update y b (y b)) U ≠ 0 := by rw [e]; exact hu.ne'
  simp only [rep, dTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_neg,
    map_mul, eval_C]
  rcases s with _ | t
  · have h1 := hQ.mul (((hU.rpow_const (p := (j : ℝ) - a) (.inl hu')).const_mul
      (Real.Gamma (d / 2 + j))).mul ((hU.add hΦ).rpow_const (p := -(d / 2 + j))
        (.inl (by simp only [Pi.add_apply, e]; exact hp.ne'))))
    refine (h1.congr_of_eventuallyEq (.of_forall fun r => by
      simp [factor, mul_assoc])).congr_deriv ?_
    simp only [factor, Pi.add_apply, Pi.mul_apply, e]
    have hm : d / 2 + j ≠ 0 := by positivity
    have hA (r : ℝ) (h : r = j - a - 1 + 1) : eval y U ^ r =
        eval y U ^ ((j : ℝ) - a - 1) * eval y U := by
      rw [h, Real.rpow_add_one hu.ne']
    have hB : (eval y U + eval y Φ) ^ (-(d / 2 + j)) =
        (eval y U + eval y Φ) ^ (-(d / 2 + j) - 1) * (eval y U + eval y Φ) := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    rw [hA (j - a) (by ring), hA (((j + 1 : ℕ) : ℝ) - (a + 1 : ℕ)) (by push_cast; ring), hB,
      show (j : ℝ) - (a + 1 : ℕ) = j - a - 1 by push_cast; ring,
      show ((j + 1 : ℕ) : ℝ) - (a + 2 : ℕ) = j - a - 1 by push_cast; ring,
      show -(d / 2 + ((j + 1 : ℕ) : ℝ)) = -(d / 2 + j) - 1 by push_cast; ring,
      show d / 2 + ((j + 1 : ℕ) : ℝ) = d / 2 + j + 1 by push_cast; ring, Real.Gamma_add_one hm]
    ring
  · have h1 := hQ.mul (((hU.rpow_const (p := -(d / 2) - a) (.inl hu')).mul_const
      (t ^ j)).mul (((hΦ.const_mul t).div hU hu').neg.exp))
    refine (h1.congr_of_eventuallyEq (.of_forall fun r => by simp [factor])).congr_deriv ?_
    simp only [factor, Pi.div_apply, Pi.neg_apply, Pi.mul_apply, e]
    have hA (r : ℝ) (k : ℕ) (h : r = -(d / 2) - a - 2 + k) : eval y U ^ r =
        eval y U ^ (-(d / 2) - a - 2) * eval y U ^ k := by
      rw [h, Real.rpow_add_natCast hu.ne']
    rw [hA (-(d / 2) - a) 2 (by push_cast; ring), hA (-(d / 2) - a - 1) 1 (by push_cast; ring),
      hA (-(d / 2) - (a + 1 : ℕ)) 1 (by push_cast; ring),
      hA (-(d / 2) - (a + 2 : ℕ)) 0 (by push_cast; ring)]
    field_simp
    ring

theorem hasDerivAt_rep (h0 : 0 < d) (l : List (MvPolynomial (Fin K) ℝ × ℕ × ℕ)) (b : Fin K)
    (s : Option ℝ) {y : Fin K → ℝ} (hy : y ∈ dom U Φ) :
    HasDerivAt (fun r => rep U Φ d l s (Function.update y b r))
      (-rep U Φ d (l.flatMap (dTerm U Φ d b)) s y) (y b) := by
  induction l with
  | nil => simpa [rep] using hasDerivAt_const (y b) (0 : ℝ)
  | cons p l ih =>
    refine ((hasDerivAt_term h0 p b s hy).add ih).congr_deriv ?_
    simp only [rep, List.flatMap_cons, List.map_append, List.sum_append]
    ring

theorem tendsto_update (y : Fin K → ℝ) (b : Fin K) :
    Filter.Tendsto (Function.update y b) (nhds (y b)) (nhds y) := by
  simpa using (continuous_const.update b continuous_id :
    Continuous (Function.update y b)).tendsto (y b)

variable (U Φ)

/-- **The iterated derivatives have the common form.** -/
theorem exists_rep (h0 : 0 < d) (k : Fin K → ℕ) :
    ∃ l : List (MvPolynomial (Fin K) ℝ × ℕ × ℕ),
      ∀ s, ∀ y ∈ dom U Φ, insPow k (gaussO U Φ d s) y = (rep U Φ d l s y : ℂ) := by
  refine insPow_induction (p := fun _ g => ∃ l : List (MvPolynomial (Fin K) ℝ × ℕ × ℕ),
    ∀ s, ∀ y ∈ dom U Φ, g s y = (rep U Φ d l s y : ℂ))
    (fun _ b g ⟨l, h⟩ => ⟨l.flatMap (dTerm U Φ d b), fun s y hy => ?_⟩)
    ⟨[(1, 0, 0)], fun _ _ _ => rfl⟩ k
  have h1 : (fun r => g s (Function.update y b r)) =ᶠ[nhds (y b)] fun r =>
      (rep U Φ d l s (Function.update y b r) : ℂ) :=
    ((tendsto_update y b).eventually ((isOpen_dom U Φ).mem_nhds hy)).mono fun r hr => h s _ hr
  change -_root_.deriv (fun r => g s (Function.update y b r)) (y b) = _
  rw [h1.deriv_eq, (hasDerivAt_rep h0 l b s hy).ofReal_comp.deriv]
  simp

/-- The polynomial `U + Φ` with complex coefficients. -/
noncomputable def total : MvPolynomial (Fin K) ℂ := map Complex.ofRealHom (U + Φ)

theorem eval_total (y : Fin K → ℝ) :
    eval (fun b => (y b : ℂ)) (total U Φ) = ((eval y U + eval y Φ : ℝ) : ℂ) := by
  rw [total, eval_map_ofReal, map_add]

/-- **The derivatives of `Γ(d/2) (U + Φ) ^ (-d/2)` by symbols.** -/
theorem insPow_none (k : Fin K → ℕ) {y : Fin K → ℝ} (hy : y ∈ dom U Φ) :
    insPow k (gaussO U Φ d none) y = Real.Gamma (d / 2) * ((-1) ^ (∑ b, k b) *
      jetEv (total U Φ) (d / 2) (fun b => (y b : ℂ)) (jetPow (total U Φ) k 1)) := by
  refine insPow_induction (ι := Unit) (f := fun _ => gaussO U Φ d none)
    (p := fun m f => ∀ y ∈ dom U Φ, f () y = Real.Gamma (d / 2) * ((-1) ^ (∑ b, m b) *
      jetEv (total U Φ) (d / 2) (fun b => (y b : ℂ)) (jetPow (total U Φ) m 1)))
    (fun m i f hf y hy => ?_) (fun y hy => ?_) k y hy
  · have h2 (r : ℝ) : (fun b => (Function.update y i r b : ℂ)) =
        Function.update (fun b => (y b : ℂ)) i (r : ℂ) := by
      funext b; by_cases hb : b = i <;> simp [hb]
    have h3 := (hasDerivAt_jetEv (total U Φ) (d / 2) (y := fun b => (y b : ℂ))
      (by rw [eval_total]; exact Complex.ofReal_mem_slitPlane.2 hy.2) i
        (jetPow (total U Φ) m 1)).comp_ofReal
    have h4 := ((tendsto_update y i).eventually ((isOpen_dom U Φ).mem_nhds hy)).mono
      fun r hr => hf _ hr
    change -_root_.deriv _ _ = _
    rw [Filter.EventuallyEq.deriv_eq h4]
    simp only [h2, deriv_const_mul_field, h3.deriv, jetPow_single_add, Pi.add_apply,
      Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true, pow_succ]
    ring
  · simp [gaussO, rep, factor, jetEv_one, eval_total, Complex.ofReal_cpow hy.2.le]

end QED.DimReg.PolyJet
end
