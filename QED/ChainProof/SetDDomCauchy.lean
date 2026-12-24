/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomHolo
public import QED.ChainProof.SetDDomOperator
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cauchy estimates for the partial derivatives of the two-loop kernel

A bound on a polydisc with radii `ρ` gives a bound on every mixed partial derivative at its
centre, with one factor `N / ρ h` for each derivative in the coordinate `h`, where `N` is at
least the total number of derivatives.
-/

public section

open Complex MvPolynomial Metric

namespace QED.ChainProof.SetDModel

/-- The closed polydisc with centre `q₀` and radii `r ρ h`. -/
@[expose] def domBox (q₀ : DomVec) (ρ : Fin 5 → ℝ) (r : ℝ) : Set DomVec :=
  {q | ∀ h, ‖q h - q₀ h‖ ≤ r * ρ h}

variable {q₀ : DomVec} {ρ : Fin 5 → ℝ}

private theorem partial_bound {N : ℝ} (hN : 0 < N) (hρ : ∀ h, 0 < ρ h)
    (hs : domBox q₀ ρ 1 ⊆ domRegion)
    (g : DomHolo) {r M : ℝ} (hr : r ≤ 1) (hg : ∀ q ∈ domBox q₀ ρ r, ‖g.1 q‖ ≤ M) (h : Fin 5) :
    ∀ q ∈ domBox q₀ ρ (r - 1 / N), ‖(domPartial h g).1 q‖ ≤ M * (N / ρ h) := by
  intro q hq
  have hupd (t : ℂ) (ht : ‖t - q h‖ ≤ ρ h / N) : Function.update q h t ∈ domBox q₀ ρ r := by
    intro j
    have hj := hq j
    rcases eq_or_ne j h with rfl | hne
    · rw [Function.update_self]
      calc ‖t - q₀ j‖ = ‖(t - q j) + (q j - q₀ j)‖ := by ring_nf
        _ ≤ ρ j / N + (r - 1 / N) * ρ j := (norm_add_le _ _).trans (add_le_add ht hj)
        _ = r * ρ j := by ring
    · rw [Function.update_of_ne hne]
      refine hj.trans (mul_le_mul_of_nonneg_right ?_ (hρ j).le)
      linarith [one_div_pos.mpr hN]
  have hreg {p : DomVec} (hp : p ∈ domBox q₀ ρ r) : p ∈ domRegion := hs fun j =>
    (hp j).trans (mul_le_mul_of_nonneg_right hr (hρ j).le)
  have hR : 0 < ρ h / N := div_pos (hρ h) hN
  have hqr : q ∈ domRegion := by
    have := hreg (hupd (q h) (by simpa using hR.le))
    rwa [Function.update_eq_self] at this
  have hu (t : ℂ) : HasDerivAt (Function.update q h) (Pi.single h 1) t :=
    hasDerivAt_update q h t
  have hd (t : ℂ) (ht : ‖t - q h‖ ≤ ρ h / N) :
      DifferentiableAt ℂ (fun t => g.1 (Function.update q h t)) t :=
    ((domHolo_analytic g _ (hreg (hupd t ht))).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hu t)).differentiableAt
  have hderiv : deriv (fun t => g.1 (Function.update q h t)) (q h) =
      fderiv ℂ g.1 q (Pi.single h 1) := by
    have h1 := (domHolo_analytic g q hqr).differentiableAt.hasFDerivAt
    rw [← Function.update_eq_self h q] at h1
    have h2 := (h1.comp_hasDerivAt (q h) (hu (q h))).deriv
    rw [Function.update_eq_self] at h2
    exact h2
  have hc := norm_deriv_le_of_forall_mem_sphere_norm_le (c := q h) (C := M)
    (f := fun t => g.1 (Function.update q h t)) hR
    (DifferentiableOn.diffContOnCl fun t ht => by
      rw [closure_ball _ hR.ne', mem_closedBall, dist_eq_norm] at ht
      exact (hd t ht).differentiableWithinAt)
    (fun t ht => hg _ (hupd t (by rw [mem_sphere, dist_eq_norm] at ht; exact ht.le)))
  rw [domPartial_apply h g hqr, norm_neg, ← hderiv]
  refine hc.trans_eq ?_
  have := (hρ h).ne'
  field_simp

private theorem partial_pow_bound {N : ℝ} (hN : 0 < N) (hρ : ∀ h, 0 < ρ h)
    (hs : domBox q₀ ρ 1 ⊆ domRegion)
    (g : DomHolo) {M : ℝ} (h : Fin 5) (n : ℕ) : ∀ {r : ℝ}, r ≤ 1 →
    (∀ q ∈ domBox q₀ ρ r, ‖g.1 q‖ ≤ M) → ∀ q ∈ domBox q₀ ρ (r - n / N),
      ‖((domPartial h ^ n) g).1 q‖ ≤ M * (N / ρ h) ^ n := by
  induction n with
  | zero => intro r _ hg q hq; simpa using hg q (by simpa using hq)
  | succ n ih =>
    intro r hr hg q hq
    have h0 : (0 : ℝ) ≤ n / N := by positivity
    have := partial_bound hN hρ hs ((domPartial h ^ n) g) (r := r - n / N) (by linarith)
      (ih hr hg) h q (by convert hq using 2; push_cast; ring)
    rw [pow_succ' (domPartial h)]
    refine this.trans_eq ?_
    ring

private theorem domAct_mono (c : Fin 6 → ℂ) (e : Fin 11 → ℕ) (g : DomHolo) :
    domAct c (domPower e) g = (∏ k : Fin 6, c k ^ e (Fin.natAdd 5 k)) •
      ((domPartial 4 ^ e (Fin.castAdd 6 4)) ((domPartial 3 ^ e (Fin.castAdd 6 3))
        ((domPartial 2 ^ e (Fin.castAdd 6 2)) ((domPartial 1 ^ e (Fin.castAdd 6 1))
          ((domPartial 0 ^ e (Fin.castAdd 6 0)) g))))) := by
  have hp (P : MvPolynomial (Fin 11) ℤ) (n : ℕ) : domAct c (P ^ n) = domAct c P ^ n := by
    induction n with
    | zero => simpa using domAct_C c 1
    | succ n ih => rw [pow_succ, domAct_mul, ih, pow_succ]
  have hs (h : Fin 5) (n : ℕ) : domAct c (X (Fin.castAdd 6 h) ^ n) = domPartial h ^ n := by
    rw [hp, domAct_castAdd]
  have hk (k : Fin 6) (n : ℕ) : domAct c (X (Fin.natAdd 5 k) ^ n) = c k ^ n • 1 := by
    rw [hp, domAct_natAdd, smul_pow, one_pow]
  have he : domPower e = (∏ k : Fin 6, X (Fin.natAdd 5 k) ^ e (Fin.natAdd 5 k)) *
      (X (Fin.castAdd 6 4) ^ e (Fin.castAdd 6 4) * (X (Fin.castAdd 6 3) ^ e (Fin.castAdd 6 3) *
        (X (Fin.castAdd 6 2) ^ e (Fin.castAdd 6 2) * (X (Fin.castAdd 6 1) ^ e (Fin.castAdd 6 1) *
          X (Fin.castAdd 6 0) ^ e (Fin.castAdd 6 0))))) := by
    rw [domPower, Fin.prod_univ_add (a := 5) (b := 6), mul_comm]
    congr 1
    rw [Fin.prod_univ_five]
    ring
  have hprod : domAct c (∏ k : Fin 6, X (Fin.natAdd 5 k) ^ e (Fin.natAdd 5 k)) =
      (∏ k : Fin 6, c k ^ e (Fin.natAdd 5 k)) • 1 := by
    simp only [Fin.prod_univ_six, domAct_mul, hk, smul_mul_smul_comm, mul_one]
  rw [he, domAct_mul, hprod, domAct_mul, domAct_mul, domAct_mul, domAct_mul]
  rw [hs, hs, hs, hs, hs]
  rfl

/-- **Mixed Cauchy estimate** for a monomial in derivatives and scalars. -/
theorem norm_domAct_power_le {N : ℝ} (hN : 0 < N) (hρ : ∀ h, 0 < ρ h)
    (hs : domBox q₀ ρ 1 ⊆ domRegion)
    (g : DomHolo) {M : ℝ} (hg : ∀ q ∈ domBox q₀ ρ 1, ‖g.1 q‖ ≤ M) (c : Fin 6 → ℂ) (e : Fin 11 → ℕ)
    (he : (∑ h : Fin 5, (e (Fin.castAdd 6 h) : ℝ)) ≤ N) :
    ‖(domAct c (domPower e) g).1 q₀‖ ≤ (∏ k : Fin 6, ‖c k‖ ^ e (Fin.natAdd 5 k)) *
      (M * ∏ h : Fin 5, (N / ρ h) ^ e (Fin.castAdd 6 h)) := by
  have h0 (k : Fin 5) : (0 : ℝ) ≤ (e (Fin.castAdd 6 k) : ℝ) / N := by positivity
  have h1 := partial_pow_bound hN hρ hs g 0 (e (Fin.castAdd 6 0)) le_rfl hg
  have h2 := partial_pow_bound hN hρ hs _ 1 (e (Fin.castAdd 6 1))
    (by linarith [h0 0]) h1
  have h3 := partial_pow_bound hN hρ hs _ 2 (e (Fin.castAdd 6 2))
    (by linarith [h0 0, h0 1]) h2
  have h4 := partial_pow_bound hN hρ hs _ 3 (e (Fin.castAdd 6 3))
    (by linarith [h0 0, h0 1, h0 2]) h3
  have h5 := partial_pow_bound hN hρ hs _ 4 (e (Fin.castAdd 6 4))
    (by linarith [h0 0, h0 1, h0 2, h0 3]) h4 q₀ fun h => by
      rw [sub_self, norm_zero]
      refine mul_nonneg ?_ (hρ h).le
      have h6 := (div_le_one hN).mpr he
      rw [Fin.sum_univ_five] at h6
      simp only [add_div] at h6
      linarith
  rw [domAct_mono, Submodule.coe_smul, Pi.smul_apply, norm_smul, norm_prod]
  simp only [norm_pow]
  refine mul_le_mul_of_nonneg_left (h5.trans_eq ?_) (by positivity)
  rw [Fin.prod_univ_five]
  simp only [mul_assoc]

end QED.ChainProof.SetDModel
