/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gaussian means of products of scalar products of lines

`gaussStatement` proves `GaussStatement`. The means are computed one scalar product at a time:
`dot_rule` and `axis_rule` are the integration by parts of `stein` for a scalar product and for the
component along the external momentum.
-/

@[expose] public section

open MeasureTheory QED.PowerCounting QED.ThreeLoopE.SetEGauss
open Function (HasTemperateGrowth)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (β : Fin 9 → ℝ) (κ : ℝ)

/-- The integral of a function of the loop momenta against the weight. -/
def avg (F : (Fin 3 → Vec) → ℝ) : ℝ := ∫ ℓ, F ℓ * Real.exp (-action L e β κ ℓ)

/-- The scalar product of a pair of lines, as a function of the loop momenta. -/
def dotL (p : Fin 9 × Fin 9) (ℓ : Fin 3 → Vec) : ℝ :=
  dotE (lineMom L e κ ℓ p.1) (lineMom L e κ ℓ p.2)

@[fun_prop]
theorem dotL_growth (p : Fin 9 × Fin 9) : HasTemperateGrowth (dotL L e κ p) := by
  unfold dotL dotE
  fun_prop

variable {β}

theorem dotL_deriv (p : Fin 9 × Fin 9) (i : Fin 9) (μ : Fin 4) (ℓ : Fin 3 → Vec) :
    ∃ A : (Fin 3 → Vec) →L[ℝ] ℝ, HasFDerivAt (dotL L e κ p) A ℓ ∧
      A (dual L β i μ) = cov L β i p.1 * lineMom L e κ ℓ p.2 μ +
        cov L β i p.2 * lineMom L e κ ℓ p.1 μ := by
  have h : HasFDerivAt (dotL L e κ p) (∑ ν, (lineMom L e κ ℓ p.1 ν • lineLin L p.2 ν +
      lineMom L e κ ℓ p.2 ν • lineLin L p.1 ν)) ℓ := by
    unfold dotL dotE
    exact HasFDerivAt.fun_sum fun ν _ =>
      (lineMom_deriv L e κ p.1 ν ℓ).mul (lineMom_deriv L e κ p.2 ν ℓ)
  refine ⟨_, h, ?_⟩
  simp only [sum_apply, smul_apply, add_apply, lineLin_dual, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem avg_lin (hA : (gMat L β).PosDef) {F G : (Fin 3 → Vec) → ℝ} (hF : HasTemperateGrowth F)
    (hG : HasTemperateGrowth G) (a b : ℝ) :
    avg L e β κ (fun ℓ => a * F ℓ + b * G ℓ) = a * avg L e β κ F + b * avg L e β κ G := by
  have h1 := (temperate_integrable L e κ hA hF).const_mul a
  have h2 := (temperate_integrable L e κ hA hG).const_mul b
  unfold avg
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  exact integral_congr_ae (ae_of_all _ fun ℓ => by ring)

/-- The rule for the component of a line along the external momentum. -/
theorem axis_rule (hA : (gMat L β).PosDef) {G D : (Fin 3 → Vec) → ℝ} (hG : HasTemperateGrowth G)
    (j : Fin 9) (hD : ∀ ℓ, fderiv ℝ G ℓ (dual L β j 1) = D ℓ) :
    avg L e β κ (fun ℓ => lineMom L e κ ℓ j 1 * G ℓ) =
      κ * mean L e β j * avg L e β κ G + avg L e β κ D := by
  have h := stein L e κ hA hG j 1
  simp only [hD] at h
  rw [show axis 1 = 1 from rfl, mul_one] at h
  exact h

/-- **The rule for a scalar product of two lines.** -/
theorem dot_rule (hA : (gMat L β).PosDef) {G : (Fin 3 → Vec) → ℝ} {D : Fin 4 → (Fin 3 → Vec) → ℝ}
    (hG : HasTemperateGrowth G) (hDg : ∀ μ, HasTemperateGrowth (D μ)) (i j : Fin 9)
    (hD : ∀ μ ℓ, fderiv ℝ G ℓ (dual L β i μ) = D μ ℓ) :
    avg L e β κ (fun ℓ => dotL L e κ (i, j) ℓ * G ℓ) =
      κ * mean L e β i * avg L e β κ (fun ℓ => lineMom L e κ ℓ j 1 * G ℓ) +
        4 * cov L β i j * avg L e β κ G +
          avg L e β κ (fun ℓ => ∑ μ, lineMom L e κ ℓ j μ * D μ ℓ) := by
  have hFg (μ : Fin 4) : HasTemperateGrowth fun ℓ => lineMom L e κ ℓ j μ * G ℓ := by fun_prop
  have hHg (μ : Fin 4) : HasTemperateGrowth fun ℓ => lineMom L e κ ℓ j μ * D μ ℓ := by
    have := hDg μ
    fun_prop
  have hGd : Differentiable ℝ G := hG.1.differentiable (by simp)
  have hstep (μ : Fin 4) :
      avg L e β κ (fun ℓ => lineMom L e κ ℓ i μ * (lineMom L e κ ℓ j μ * G ℓ)) =
      κ * mean L e β i * axis μ * avg L e β κ (fun ℓ => lineMom L e κ ℓ j μ * G ℓ) +
        (cov L β i j * avg L e β κ G + 1 * avg L e β κ fun ℓ => lineMom L e κ ℓ j μ * D μ ℓ) := by
    rw [← avg_lin L e κ hA hG (hHg μ)]
    refine (stein L e κ hA (hFg μ) i μ).trans ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
    have h := ((lineMom_deriv L e κ j μ ℓ).mul (hGd ℓ).hasFDerivAt).fderiv
    change fderiv ℝ (fun ℓ => lineMom L e κ ℓ j μ * G ℓ) ℓ = _ at h
    simp only
    rw [h]
    simp only [smul_apply, add_apply, lineLin_dual, hD, smul_eq_mul, ite_true]
    ring
  have hsum {F : Fin 4 → (Fin 3 → Vec) → ℝ} (hF : ∀ μ, HasTemperateGrowth (F μ)) :
      avg L e β κ (fun ℓ => ∑ μ, F μ ℓ) = ∑ μ, avg L e β κ (F μ) := by
    unfold avg
    rw [← integral_finsetSum _ fun μ _ => temperate_integrable L e κ hA (hF μ)]
    simp only [Finset.sum_mul]
  have e1 : (fun ℓ => dotL L e κ (i, j) ℓ * G ℓ) =
      fun ℓ => ∑ μ, lineMom L e κ ℓ i μ * (lineMom L e κ ℓ j μ * G ℓ) := by
    funext ℓ
    rw [dotL, dotE, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => by ring
  rw [e1, hsum fun μ => by fun_prop, hsum hHg]
  simp only [hstep, axis, Fin.sum_univ_four]
  simp
  ring

/-! ### The means -/

/-- The mean of the component of a line along the external momentum times a product of at most two
scalar products, without the factor `κ`. -/
def axisMean (c : Fin 9 → Fin 9 → ℝ) (m : Fin 9 → ℝ) (z : ℝ) (j : Fin 9) :
    List (Fin 9 × Fin 9) → ℝ
  | [] => m j
  | [p] => m j * meanOne c m z p + (c j p.1 * m p.2 + c j p.2 * m p.1)
  | [p, q] => m j * pairMean c m z [p, q] +
      (c j p.1 * axisMean c m z p.2 [q] + c j p.2 * axisMean c m z p.1 [q]) +
      (c j q.1 * axisMean c m z q.2 [p] + c j q.2 * axisMean c m z q.1 [p])
  | _ => 0

variable (hA : (gMat L β).PosDef)

include hA


theorem axis_none (j : Fin 9) : avg L e β κ (fun ℓ => lineMom L e κ ℓ j 1) =
    avg L e β κ (fun _ => 1) * (κ * mean L e β j) := by
  have h := axis_rule L e κ hA (G := fun _ => 1) (D := fun _ => 0) (by fun_prop) j
    fun ℓ => by simp
  simp only [mul_one] at h
  rw [h]
  simp only [avg, zero_mul, integral_zero]
  ring

theorem avg_one (p : Fin 9 × Fin 9) : avg L e β κ (dotL L e κ p) =
    avg L e β κ (fun _ => 1) * meanOne (cov L β) (mean L e β) (κ ^ 2) p := by
  have h := dot_rule L e κ hA (G := fun _ => 1) (D := fun _ _ => 0) (by fun_prop)
    (fun _ => by fun_prop) p.1 p.2 fun μ ℓ => by simp
  simp only [mul_one, mul_zero, Finset.sum_const_zero, axis_none L e κ hA] at h
  refine h.trans ?_
  rw [show avg L e β κ (fun _ => 0) = 0 by simp [avg], meanOne]
  ring

theorem axis_one (j : Fin 9) (p : Fin 9 × Fin 9) :
    avg L e β κ (fun ℓ => lineMom L e κ ℓ j 1 * dotL L e κ p ℓ) = avg L e β κ (fun _ => 1) *
      (κ * axisMean (cov L β) (mean L e β) (κ ^ 2) j [p]) := by
  rw [axis_rule L e κ hA (dotL_growth L e κ p) j (D := fun ℓ =>
    cov L β j p.1 * lineMom L e κ ℓ p.2 1 + cov L β j p.2 * lineMom L e κ ℓ p.1 1) fun ℓ => by
      obtain ⟨A, h1, h2⟩ := dotL_deriv L e κ (β := β) p j 1 ℓ
      rw [h1.fderiv, h2],
    avg_lin L e κ hA (by fun_prop) (by fun_prop), axis_none L e κ hA, axis_none L e κ hA,
    avg_one L e κ hA, axisMean]
  ring

theorem avg_two (p q : Fin 9 × Fin 9) : avg L e β κ (fun ℓ => dotL L e κ p ℓ * dotL L e κ q ℓ) =
    avg L e β κ (fun _ => 1) * pairMean (cov L β) (mean L e β) (κ ^ 2) [p, q] := by
  have h := dot_rule L e κ hA (dotL_growth L e κ q) (D := fun μ ℓ =>
    cov L β p.1 q.1 * lineMom L e κ ℓ q.2 μ + cov L β p.1 q.2 * lineMom L e κ ℓ q.1 μ)
    (fun μ => by fun_prop) p.1 p.2 fun μ ℓ => by
      obtain ⟨A, h1, h2⟩ := dotL_deriv L e κ (β := β) q p.1 μ ℓ
      rw [h1.fderiv, h2]
  have e1 : (fun ℓ => ∑ μ, lineMom L e κ ℓ p.2 μ * (cov L β p.1 q.1 * lineMom L e κ ℓ q.2 μ +
      cov L β p.1 q.2 * lineMom L e κ ℓ q.1 μ)) = fun ℓ =>
      cov L β p.1 q.1 * dotL L e κ (p.2, q.2) ℓ + cov L β p.1 q.2 * dotL L e κ (p.2, q.1) ℓ := by
    funext ℓ
    simp only [dotL, dotE, Fin.sum_univ_four]
    ring
  rw [e1, avg_lin L e κ hA (by fun_prop) (by fun_prop), axis_one L e κ hA, avg_one L e κ hA,
    avg_one L e κ hA, avg_one L e κ hA] at h
  refine h.trans ?_
  simp only [axisMean, pairMean, meanOne, linkTwo]
  ring

theorem axis_two (j : Fin 9) (p q : Fin 9 × Fin 9) :
    avg L e β κ (fun ℓ => lineMom L e κ ℓ j 1 * (dotL L e κ p ℓ * dotL L e κ q ℓ)) =
      avg L e β κ (fun _ => 1) *
        (κ * axisMean (cov L β) (mean L e β) (κ ^ 2) j [p, q]) := by
  have h := axis_rule L e κ hA (G := fun ℓ => dotL L e κ p ℓ * dotL L e κ q ℓ) (by fun_prop) j
    (D := fun ℓ => 1 * (cov L β j p.1 * (lineMom L e κ ℓ p.2 1 * dotL L e κ q ℓ) +
      cov L β j p.2 * (lineMom L e κ ℓ p.1 1 * dotL L e κ q ℓ)) +
      1 * (cov L β j q.1 * (lineMom L e κ ℓ q.2 1 * dotL L e κ p ℓ) +
        cov L β j q.2 * (lineMom L e κ ℓ q.1 1 * dotL L e κ p ℓ))) fun ℓ => by
      obtain ⟨A, h1, h2⟩ := dotL_deriv L e κ (β := β) p j 1 ℓ
      obtain ⟨B, h3, h4⟩ := dotL_deriv L e κ (β := β) q j 1 ℓ
      have h5 := (h1.mul h3).fderiv
      change fderiv ℝ (fun ℓ => dotL L e κ p ℓ * dotL L e κ q ℓ) ℓ = _ at h5
      rw [h5]
      simp only [smul_apply, add_apply, h2, h4, smul_eq_mul]
      ring
  rw [avg_lin L e κ hA (by fun_prop) (by fun_prop), avg_lin L e κ hA (by fun_prop) (by fun_prop),
    avg_lin L e κ hA (by fun_prop) (by fun_prop), avg_two L e κ hA, axis_one L e κ hA,
    axis_one L e κ hA, axis_one L e κ hA, axis_one L e κ hA] at h
  refine h.trans ?_
  simp only [axisMean]
  ring

theorem avg_three (p q r : Fin 9 × Fin 9) :
    avg L e β κ (fun ℓ => dotL L e κ p ℓ * (dotL L e κ q ℓ * dotL L e κ r ℓ)) =
      avg L e β κ (fun _ => 1) * pairMean (cov L β) (mean L e β) (κ ^ 2) [p, q, r] := by
  have h := dot_rule L e κ hA (G := fun ℓ => dotL L e κ q ℓ * dotL L e κ r ℓ) (by fun_prop)
    (D := fun μ ℓ => (cov L β p.1 q.1 * lineMom L e κ ℓ q.2 μ +
      cov L β p.1 q.2 * lineMom L e κ ℓ q.1 μ) * dotL L e κ r ℓ +
        (cov L β p.1 r.1 * lineMom L e κ ℓ r.2 μ +
          cov L β p.1 r.2 * lineMom L e κ ℓ r.1 μ) * dotL L e κ q ℓ)
    (fun μ => by fun_prop) p.1 p.2 fun μ ℓ => by
      obtain ⟨A, h1, h2⟩ := dotL_deriv L e κ (β := β) q p.1 μ ℓ
      obtain ⟨B, h3, h4⟩ := dotL_deriv L e κ (β := β) r p.1 μ ℓ
      have h5 := (h1.mul h3).fderiv
      change fderiv ℝ (fun ℓ => dotL L e κ q ℓ * dotL L e κ r ℓ) ℓ = _ at h5
      rw [h5]
      simp only [smul_apply, add_apply, h2, h4, smul_eq_mul]
      ring
  have e1 : (fun ℓ => ∑ μ, lineMom L e κ ℓ p.2 μ * ((cov L β p.1 q.1 * lineMom L e κ ℓ q.2 μ +
      cov L β p.1 q.2 * lineMom L e κ ℓ q.1 μ) * dotL L e κ r ℓ +
        (cov L β p.1 r.1 * lineMom L e κ ℓ r.2 μ +
          cov L β p.1 r.2 * lineMom L e κ ℓ r.1 μ) * dotL L e κ q ℓ)) = fun ℓ =>
      1 * (cov L β p.1 q.1 * (dotL L e κ (p.2, q.2) ℓ * dotL L e κ r ℓ) +
        cov L β p.1 q.2 * (dotL L e κ (p.2, q.1) ℓ * dotL L e κ r ℓ)) +
      1 * (cov L β p.1 r.1 * (dotL L e κ (p.2, r.2) ℓ * dotL L e κ q ℓ) +
        cov L β p.1 r.2 * (dotL L e κ (p.2, r.1) ℓ * dotL L e κ q ℓ)) := by
    funext ℓ
    have hd (a b : Fin 9) : dotL L e κ (a, b) ℓ =
        ∑ μ, lineMom L e κ ℓ a μ * lineMom L e κ ℓ b μ := rfl
    simp only [hd, Fin.sum_univ_four]
    ring
  rw [e1, avg_lin L e κ hA (by fun_prop) (by fun_prop),
    avg_lin L e κ hA (by fun_prop) (by fun_prop), avg_lin L e κ hA (by fun_prop) (by fun_prop),
    axis_two L e κ hA] at h
  simp only [avg_two L e κ hA] at h
  refine h.trans ?_
  have s (i j : Fin 9) := cov_symm L (β := β) i j
  simp only [axisMean, pairMean, meanOne, linkTwo, circle, chain, s]
  ring

omit hA in
/-- **The Gaussian mean of a product of scalar products of lines.** -/
theorem gaussStatement : GaussStatement := by
  intro L e β hA κ P hP
  have hg : HasTemperateGrowth fun ℓ => pairProduct (lineMom L e κ ℓ) P := by
    clear hP
    induction P with
    | nil => simp [pairProduct]
    | cons p P ih =>
      have : (fun ℓ => pairProduct (lineMom L e κ ℓ) (p :: P)) =
          fun ℓ => dotL L e κ p ℓ * pairProduct (lineMom L e κ ℓ) P := by
        funext ℓ
        rw [pairProduct, List.map_cons, List.prod_cons]
        rfl
      rw [this]
      fun_prop
  refine ⟨temperate_integrable L e κ hA hg, ?_⟩
  have hZ : avg L e β κ (fun _ => 1) =
      Real.pi ^ 6 * ((gU L β)⁻¹ ^ 2 * Real.exp (-(κ ^ 2 * rad L e β))) := by
    simp only [avg, one_mul]
    exact integral_action L e κ hA
  rw [← hZ]
  change avg L e β κ (fun ℓ => pairProduct (lineMom L e κ ℓ) P) = _
  match P, hP with
  | [], _ => simp [pairProduct, pairMean]
  | [p], _ =>
    rw [pairMean, ← avg_one L e κ hA]
    simp only [pairProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl
  | [p, q], _ =>
    rw [← avg_two L e κ hA]
    simp only [pairProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl
  | [p, q, r], _ =>
    rw [← avg_three L e κ hA]
    simp only [pairProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl
  | _ :: _ :: _ :: _ :: _, h =>
    simp only [List.length_cons] at h
    omega

end

end QED.FourLoop.QuenchedLoop.Electron
end
