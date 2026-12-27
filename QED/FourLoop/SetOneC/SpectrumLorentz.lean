/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumSquare
public import QED.TwoLoop.LoopPolySubst

/-!
# Lorentz covariance of the energy-first integral at any loop order

A Lorentz transformation applied to the external momentum of a product of line factors can be
moved to the line momenta (`jef_lorentz`). At a fixed point of the simplex the integral is a
polynomial against a power of a quadratic form, where the covariance follows from the Wick
rotation. The general case follows from the Feynman parameters.
-/

@[expose] public section

open Complex MeasureTheory Filter Matrix MvPolynomial
open QED.WickModel QED.PowerCounting QED.TwoLoop QED.GradedProof.X0
open QED.TwoLoop.Bridge (propDenom IsLoopPoly)
open QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.Integration.ChengWu (openSimplex)

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {L m : ℕ} {a : Fin (m + 1) → Fin L → ℤ} {c M : Fin (m + 1) → ℝ}
  {d : Fin (m + 1) → ℕ} {ε : ℝ}

/-- A polynomial of a line momentum is a polynomial of the loop momenta. -/
theorem line_loopPoly (r : Fin L → ℤ) (q : Fin 4 → ℝ) {n : ℕ} {N : (Fin 4 → ℝ) → ℂ}
    (h : AffPoly n N) : IsLoopPoly L n fun ℓ => N (reading r ℓ + q) := by
  induction h with
  | const z => exact IsLoopPoly.const z
  | aff u w =>
    refine (IsLoopPoly.const u).add (IsLoopPoly.sum _ fun ν _ => ?_)
    refine IsLoopPoly.const_mul (w ν) ?_
    have h1 : (fun ℓ : Loops L => (((reading r ℓ + q) ν : ℝ) : ℂ)) =
        fun ℓ => (∑ s ∈ Finset.univ, ((r s : ℝ) : ℂ) * ((ℓ s ν : ℝ) : ℂ)) + (q ν : ℂ) := by
      funext ℓ
      rw [Pi.add_apply, reading_apply]
      push_cast
      rfl
    rw [h1]
    exact (IsLoopPoly.sum _ fun s _ => (IsLoopPoly.coord s ν le_rfl).const_mul _).add
      (IsLoopPoly.const _)
  | mul _ _ ih ih' => exact ih.mul ih'
  | add _ _ ih ih' => exact ih.add ih'
  | mono hd _ ih => exact ih.mono hd

/-- Numerators stay polynomials under linear maps of the momentum. -/
theorem affPoly_matrix (Λ : Matrix (Fin 4) (Fin 4) ℝ) {n : ℕ} {N : (Fin 4 → ℝ) → ℂ}
    (h : AffPoly n N) : AffPoly n fun k => N (Λ *ᵥ k) := by
  induction h with
  | const z => exact AffPoly.const z
  | aff u w =>
    refine (congrArg (AffPoly 1) (funext fun k => ?_)).mp
      (AffPoly.aff u fun ν => ∑ μ, w μ * (Λ μ ν : ℂ))
    simp only [mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by ring
  | mul _ _ ih ih' => exact ih.mul ih'
  | add _ _ ih ih' => exact ih.add ih'
  | mono hd _ ih => exact ih.mono hd

variable {Λ : Matrix (Fin 4) (Fin 4) ℝ}

theorem reading_matrix (r : Fin L → ℤ) (ℓ : Loops L) :
    reading r (fun s => Λ *ᵥ ℓ s) = Λ *ᵥ reading r ℓ := by
  simp only [reading, mulVec_sum, mulVec_smul]

/-- **Covariance at a fixed point of the simplex.** -/
theorem fixed_lorentz (ha : Spanning a) (hΛ : Λ * wickCovMetric * Λᵀ = wickCovMetric)
    (hdot : ∀ p, Minkowski.dot (Λ *ᵥ p) (Λ *ᵥ p) = Minkowski.dot p p)
    {N : Fin (m + 1) → (Fin 4 → ℝ) → ℂ} (hN : ∀ i, AffPoly (d i) (N i)) (hε : 0 < ε)
    (hn : ∑ i, d i + 4 * L < 2 * (m + 1)) {x : Fin m → ℝ} (hx : x ∈ openSimplex m)
    (k : Fin 4 → ℝ) :
    jointEnergyFirstIntegral L (fun ℓ =>
      (∏ i, N i (momentum (a i) (c i • (Λ *ᵥ k)) ℓ)) * ((∑ i, (simplexPoint x i : ℂ) *
        propDenom (M i) ε (momentum (a i) (c i • (Λ *ᵥ k)) ℓ)) ^ (m + 1))⁻¹) =
    jointEnergyFirstIntegral L (fun ℓ =>
      (∏ i, N i (Λ *ᵥ momentum (a i) (c i • k) ℓ)) * ((∑ i, (simplexPoint x i : ℂ) *
        propDenom (M i) ε (momentum (a i) (c i • k) ℓ)) ^ (m + 1))⁻¹) := by
  classical
  have hpd := quadMat_posDef ha hx
  set w := term a c M ε (Minkowski.dot k k) x with hw
  have hwi : w.im < 0 := by simpa [hw, term] using hε
  obtain ⟨Q, hQ, hev⟩ := IsLoopPoly.prod Finset.univ d fun i _ =>
    line_loopPoly (a i) (resid a c x i • (Λ *ᵥ k)) (hN i)
  have hQ' : Q.totalDegree + 4 * L < 2 * (m + 1) := by omega
  have h1 : (fun ℓ : Loops L => (∏ i, N i (momentum (a i) (c i • (Λ *ᵥ k)) ℓ)) *
      ((∑ i, (simplexPoint x i : ℂ) *
        propDenom (M i) ε (momentum (a i) (c i • (Λ *ᵥ k)) ℓ)) ^ (m + 1))⁻¹) =
      fun ℓ => (fun ℓ : Loops L => eval (fun j => (ℓ j.1 j.2 : ℂ)) Q *
        ((((minkQuad (quadMat a x) ℓ : ℝ) : ℂ) + w) ^ (m + 1))⁻¹)
          (ℓ + shifted a c x (Λ *ᵥ k)) := by
    funext ℓ
    rw [comb_square ha M ε hx, hdot]
    simp only [momentum_shifted (c := c) x (Λ *ᵥ k)]
    rw [← hev]
  have h2 : (fun ℓ : Loops L => (∏ i, N i (Λ *ᵥ momentum (a i) (c i • k) ℓ)) *
      ((∑ i, (simplexPoint x i : ℂ) *
        propDenom (M i) ε (momentum (a i) (c i • k) ℓ)) ^ (m + 1))⁻¹) =
      fun ℓ => (fun ℓ : Loops L => eval (fun j => (ℓ j.1 j.2 : ℂ)) (lorentzSubst Λ Q) *
        ((((minkQuad (quadMat a x) ℓ : ℝ) : ℂ) + w) ^ (m + 1))⁻¹) (ℓ + shifted a c x k) := by
    funext ℓ
    rw [comb_square ha M ε hx]
    simp only [momentum_shifted (c := c) x k]
    rw [eval_lorentzSubst]
    have h3 := hev fun s => Λ *ᵥ (ℓ + shifted a c x k) s
    have h4 : (fun j : Fin L × Fin 4 => ∑ ν, (Λ j.2 ν : ℂ) *
        (((ℓ + shifted a c x k) j.1 ν : ℝ) : ℂ)) =
        fun j => (((Λ *ᵥ (ℓ + shifted a c x k) j.1) j.2 : ℝ) : ℂ) := by
      funext j
      simp only [mulVec, dotProduct]
      push_cast
      rfl
    rw [h4, ← h3]
    simp only [reading_matrix, mulVec_add, mulVec_smul]
    rfl
  rw [h1, h2, jef_translate (fun ℓ : Loops L => eval (fun j => (ℓ j.1 j.2 : ℂ)) Q *
    ((((minkQuad (quadMat a x) ℓ : ℝ) : ℂ) + w) ^ (m + 1))⁻¹),
    jef_translate (fun ℓ : Loops L => eval (fun j => (ℓ j.1 j.2 : ℂ)) (lorentzSubst Λ Q) *
      ((((minkQuad (quadMat a x) ℓ : ℝ) : ℂ) + w) ^ (m + 1))⁻¹),
    jointEnergyFirstIntegral_eval_lorentzSubst hpd hwi hΛ Q hQ']

/-- **Covariance of the energy-first integral.** -/
theorem jef_lorentz (hm : 0 < m) (ha : Spanning a) (hΛ : Λ * wickCovMetric * Λᵀ = wickCovMetric)
    (hdot : ∀ p, Minkowski.dot (Λ *ᵥ p) (Λ *ᵥ p) = Minkowski.dot p p)
    {N : Fin (m + 1) → (Fin 4 → ℝ) → ℂ} (hN : ∀ i, AffPoly (d i) (N i)) (hd : ∀ i, d i ≤ 2)
    (hε : 0 < ε) (hn : ∑ i, d i + 4 * L < 2 * (m + 1))
    (h₁ : Integrable (factorBound (E := ℝ) a fun i => 2 - d i))
    (h₄ : Integrable (factorBound (E := Fin 4 → ℝ) a fun i => 2 - d i)) (k : Fin 4 → ℝ) :
    jointEnergyFirstIntegral L (fun ℓ => ∏ i, (N i (momentum (a i) (c i • (Λ *ᵥ k)) ℓ) *
      (propDenom (M i) ε (momentum (a i) (c i • (Λ *ᵥ k)) ℓ))⁻¹)) =
    jointEnergyFirstIntegral L (fun ℓ => ∏ i, (N i (Λ *ᵥ momentum (a i) (c i • k) ℓ) *
      (propDenom (M i) ε (Λ *ᵥ momentum (a i) (c i • k) ℓ))⁻¹)) := by
  have hp : ∀ i p, propDenom (M i) ε (Λ *ᵥ p) = propDenom (M i) ε p := fun i p => by
    simp only [propDenom, hdot]
  simp only [hp]
  rw [feynman hm N hN hd hε h₁ h₄, feynman hm (fun i k => N i (Λ *ᵥ k))
    (fun i => affPoly_matrix Λ (hN i)) hd hε h₁ h₄]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_open hm] with x hx
  exact fixed_lorentz ha hΛ hdot hN hε hn hx k

end

end QED.FourLoop.DressedLoop.Spectrum

end
