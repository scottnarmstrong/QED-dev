/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Mixed Schwinger jets with polynomial dependence on the dimension

The functions `R(d, z) U(z) ^ (-(d / 2 + m)) exp (-F(z) / U(z))`, with `R` a polynomial in the
coordinates whose coefficients are polynomials in the dimension `d`, are closed under every
negative coordinate derivative. The polynomial `R` and the integer `m` do not depend on `d`, so
convergence statements for large real part of a line parameter use finitely many monomials.
-/

public section

open Complex MvPolynomial Filter
open scoped Topology

namespace QED.ChainProof.SetDIdent

variable {N : ℕ} (U F : MvPolynomial (Fin N) ℝ)

/-- The value at dimension `d` and real point `z` of a polynomial with coefficients in `ℂ[d]`. -/
@[expose] noncomputable def jetEval (d : ℂ) (z : Fin N → ℝ) :
    MvPolynomial (Fin N) (Polynomial ℂ) →+* ℂ :=
  eval₂Hom (Polynomial.evalRingHom d) (fun a => (z a : ℂ))

/-- The jet with numerator `R` and determinant shift `m`. -/
@[expose] noncomputable def jetTerm (R : MvPolynomial (Fin N) (Polynomial ℂ)) (m : ℕ) (d : ℂ)
    (z : Fin N → ℝ) : ℂ :=
  jetEval d z R * ((eval z U : ℂ) ^ (-(d / 2 + m)) * exp (-((eval z F / eval z U : ℝ) : ℂ)))

/-- A family of functions given by one jet on the locus where `U` is positive. -/
@[expose] def IsJet (g : ℂ → (Fin N → ℝ) → ℂ) : Prop :=
  ∃ (R : MvPolynomial (Fin N) (Polynomial ℂ)) (m : ℕ),
    ∀ d z, 0 < eval z U → g d z = jetTerm U F R m d z

private noncomputable def lift (P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin N) (Polynomial ℂ) :=
  map (Polynomial.C.comp ofRealHom) P

private theorem jetEval_lift (d : ℂ) (z : Fin N → ℝ) (P : MvPolynomial (Fin N) ℝ) :
    jetEval d z (lift P) = (eval z P : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [jetEval, lift]
  | add p q hp hq => simp only [lift, map_add, ofReal_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [lift, map_mul, ofReal_mul] at hp ⊢
    rw [hp]
    simp [jetEval]

private theorem hasDerivAt_update_coord (z : Fin N → ℝ) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => (Function.update z i t j : ℂ)) (if j = i then 1 else 0) (z i) := by
  by_cases h : j = i
  · subst h
    simpa using (hasDerivAt_id (z j)).ofReal_comp
  · simpa [Function.update_of_ne h, h] using hasDerivAt_const (z i) (z j : ℂ)

private theorem hasDerivAt_jetEval (d : ℂ) (z : Fin N → ℝ) (i : Fin N)
    (R : MvPolynomial (Fin N) (Polynomial ℂ)) :
    HasDerivAt (fun t => jetEval d (Function.update z i t) R) (jetEval d z (pderiv i R))
      (z i) := by
  induction R using MvPolynomial.induction_on with
  | C a => simpa [jetEval] using hasDerivAt_const (z i) (Polynomial.eval d a)
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p j hp =>
    have h := hp.fun_mul (hasDerivAt_update_coord z i j)
    simp only [Function.update_eq_self] at h
    have hX (y : Fin N → ℝ) : jetEval d y (X j) = (y j : ℂ) := by simp [jetEval]
    have hp' : jetEval d z (pderiv i (p * X j)) =
        jetEval d z (pderiv i p) * z j + jetEval d z p * (if j = i then 1 else 0) := by
      rw [pderiv_mul, map_add, map_mul, map_mul, hX, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    rw [hp']
    simpa only [map_mul, hX] using h

private theorem hasDerivAt_real_eval (z : Fin N → ℝ) (i : Fin N) (P : MvPolynomial (Fin N) ℝ) :
    HasDerivAt (fun t => (eval (Function.update z i t) P : ℂ)) (eval z (pderiv i P) : ℂ)
      (z i) := by
  have h := hasDerivAt_jetEval 0 z i (lift P)
  have hp : pderiv i (lift P) = lift (pderiv i P) := pderiv_map
  rw [hp] at h
  simpa only [jetEval_lift] using h

private noncomputable def nextNum (i : Fin N) (R : MvPolynomial (Fin N) (Polynomial ℂ)) (m : ℕ) :
    MvPolynomial (Fin N) (Polynomial ℂ) :=
  C (Polynomial.C (1 / 2) * Polynomial.X + Polynomial.C (m : ℂ)) * lift U * lift (pderiv i U) * R +
    (lift (pderiv i F) * lift U - lift F * lift (pderiv i U)) * R - lift U ^ 2 * pderiv i R

/-- The negative derivative of a jet is the jet with numerator `nextNum` and shift `m + 2`. -/
private theorem hasDerivAt_jetTerm (R : MvPolynomial (Fin N) (Polynomial ℂ)) (m : ℕ) (d : ℂ)
    (i : Fin N) {z : Fin N → ℝ} (hU : 0 < eval z U) :
    HasDerivAt (fun t => jetTerm U F R m d (Function.update z i t))
      (-jetTerm U F (nextNum U F i R m) (m + 2) d z) (z i) := by
  have hu0 : (eval z U : ℂ) ≠ 0 := ofReal_ne_zero.mpr hU.ne'
  have hu := hasDerivAt_real_eval z i U
  have hf := hasDerivAt_real_eval z i F
  have hs : (eval (Function.update z i (z i)) U : ℂ) ∈ slitPlane := by
    rw [Function.update_eq_self]
    exact ofReal_mem_slitPlane.mpr hU
  have hp := (Complex.hasStrictDerivAt_cpow_const (c := -(d / 2 + m)) hs).hasDerivAt.comp (z i) hu
  have hq := (hf.div hu (by rwa [Function.update_eq_self])).neg.cexp
  have h := (hasDerivAt_jetEval d z i R).mul (hp.mul hq)
  simp only [Function.comp_def, Function.update_eq_self, Pi.mul_def, Pi.neg_apply,
    Pi.div_apply] at h
  have hfun : (fun t => jetTerm U F R m d (Function.update z i t)) = fun t =>
      jetEval d (Function.update z i t) R * ((eval (Function.update z i t) U : ℂ) ^
        (-(d / 2 + m)) * exp (-((eval (Function.update z i t) F : ℂ) /
          (eval (Function.update z i t) U : ℂ)))) := by
    funext t
    simp only [jetTerm, ofReal_div]
  rw [hfun]
  refine h.congr_deriv ?_
  have hN : jetEval d z (nextNum U F i R m) =
      (d / 2 + m) * eval z U * eval z (pderiv i U) * jetEval d z R +
        (eval z (pderiv i F) * eval z U - eval z F * eval z (pderiv i U)) * jetEval d z R -
        (eval z U : ℂ) ^ 2 * jetEval d z (pderiv i R) := by
    have hC : jetEval d z (C (Polynomial.C (1 / 2) * Polynomial.X + Polynomial.C (m : ℂ))) =
        d / 2 + m := by
      simp [jetEval]
      ring
    rw [nextNum, map_sub, map_add, map_mul, map_mul, map_mul, hC]
    simp only [map_sub, map_mul, map_pow, jetEval_lift]
  have hc : -(d / 2 + ((m + 2 : ℕ) : ℂ)) = -(d / 2 + m) - 2 := by push_cast; ring
  rw [jetTerm, hN, hc, cpow_sub _ _ hu0, cpow_sub _ _ hu0, cpow_one, cpow_ofNat, ofReal_div]
  field_simp
  ring

/-- A jet family has the expected coordinate derivative, and the negative derivative is again
a jet family. -/
theorem IsJet.negDeriv {g : ℂ → (Fin N → ℝ) → ℂ} (hg : IsJet U F g) (i : Fin N) :
    IsJet U F (fun d z => -deriv (fun t => g d (Function.update z i t)) (z i)) ∧
      ∀ d z, 0 < eval z U → HasDerivAt (fun t => g d (Function.update z i t))
        (deriv (fun t => g d (Function.update z i t)) (z i)) (z i) := by
  obtain ⟨R, m, hR⟩ := hg
  have h (d : ℂ) (z : Fin N → ℝ) (hU : 0 < eval z U) :
      HasDerivAt (fun t => g d (Function.update z i t))
        (-jetTerm U F (nextNum U F i R m) (m + 2) d z) (z i) := by
    refine (hasDerivAt_jetTerm U F R m d i hU).congr_of_eventuallyEq ?_
    have hc : Continuous fun t : ℝ => eval (Function.update z i t) U :=
      (MvPolynomial.continuous_eval U).comp (continuous_const.update i continuous_id)
    have hpos : ∀ᶠ t in 𝓝 (z i), 0 < eval (Function.update z i t) U :=
      hc.continuousAt.eventually (lt_mem_nhds (by simpa only [Function.update_eq_self] using hU))
    exact hpos.mono fun t ht => hR d _ ht
  refine ⟨⟨nextNum U F i R m, m + 2, fun d z hU => ?_⟩, fun d z hU => ?_⟩
  · change -deriv _ _ = _
    rw [(h d z hU).deriv, neg_neg]
  · rw [(h d z hU).deriv]
    exact h d z hU

/-- Jet families are entire in the dimension at every point with `U` positive. -/
theorem IsJet.differentiable {g : ℂ → (Fin N → ℝ) → ℂ} (hg : IsJet U F g) {z : Fin N → ℝ}
    (hU : 0 < eval z U) : Differentiable ℂ fun d => g d z := by
  obtain ⟨R, m, hR⟩ := hg
  have hu0 : (eval z U : ℂ) ≠ 0 := ofReal_ne_zero.mpr hU.ne'
  simp only [hR _ z hU, jetTerm]
  have h1 : Differentiable ℂ fun d => jetEval d z R := by
    clear hR
    induction R using MvPolynomial.induction_on with
    | C a => simpa [jetEval] using a.differentiable
    | add p q hp hq => simpa only [map_add] using hp.fun_add hq
    | mul_X p j hp =>
      have hX (d : ℂ) : jetEval d z (X j) = (z j : ℂ) := by simp [jetEval]
      simpa only [map_mul, hX] using hp.mul_const (z j : ℂ)
  refine h1.mul (Differentiable.mul_const (fun d => ?_) _)
  exact ((differentiableAt_id.div_const 2).add_const _).neg.const_cpow (Or.inl hu0)

/-- Each jet is measurable. -/
theorem measurable_jetTerm (R : MvPolynomial (Fin N) (Polynomial ℂ)) (m : ℕ) (d : ℂ) :
    Measurable (jetTerm U F R m d) := by
  have hu : Measurable fun z : Fin N → ℝ => eval z U := (MvPolynomial.continuous_eval U).measurable
  have hf : Measurable fun z : Fin N → ℝ => eval z F := (MvPolynomial.continuous_eval F).measurable
  have h1 : Measurable fun z : Fin N → ℝ => jetEval d z R := by
    induction R using MvPolynomial.induction_on with
    | C a => simp [jetEval]
    | add p q hp hq => simpa only [map_add] using hp.fun_add hq
    | mul_X p j hp =>
      have hX (z : Fin N → ℝ) : jetEval d z (X j) = (z j : ℂ) := by simp [jetEval]
      simpa only [map_mul, hX] using
        hp.fun_mul (measurable_pi_apply (X := fun _ => ℝ) j).complex_ofReal
  exact h1.mul (((measurable_ofReal.comp hu).pow_const _).mul
    (measurable_ofReal.comp (hf.div hu)).neg.cexp)

end QED.ChainProof.SetDIdent
