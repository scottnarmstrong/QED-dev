/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertStatements
import QED.TotalProof.LblRedEval

/-!
# The averaged integrand as a combination of four functions

* `startSum_split`: the contracted integrand is linear in the products of the axis components, and
  only the coefficient of degree zero contains the mass, as the factor `m²`;
* `startSplit`: the statement `StartSplit`.
-/

public section

open QED.ChainProof.SetDModel (DomPoly domDigit)

namespace QED.TotalProof.Lbl

/-- The degree in the first two variables is at most two; the mass variable has the exponent one in
degree zero and the exponent zero otherwise. -/
private def massOk (p : DomPoly) : Bool :=
  p.all fun s => Nat.ble (domDigit 0 s.1 + domDigit 1 s.1) 2 &&
    Nat.beq (domDigit 5 s.1) (1 - (domDigit 0 s.1 + domDigit 1 s.1))

private theorem massOk₀ : massOk startPoly₀ = true := by decide +kernel

private theorem massOk₁ : massOk startPoly₁ = true := by decide +kernel

private theorem massOk₂ : massOk startPoly₂ = true := by decide +kernel

/-- The indicator of one pair of exponents. -/
private def unitM (i j : ℕ) : ℕ → ℕ → ℝ := fun a b => if a = i ∧ b = j then 1 else 0

/-- The combination of the six coefficients. -/
private noncomputable def sixSum (M : ℕ → ℕ → ℝ) (e : ℝ) (c : ℕ → ℕ → ℝ) : ℝ :=
  e * M 0 0 * c 0 0 + M 1 0 * c 1 0 + M 0 1 * c 0 1 + M 2 0 * c 2 0 + M 0 2 * c 0 2 + M 1 1 * c 1 1

private theorem startTerm_split (M : ℕ → ℕ → ℝ) (a b g e x y : ℝ) (s : ℕ × ℤ)
    (h : domDigit 0 s.1 + domDigit 1 s.1 ≤ 2)
    (h5 : domDigit 5 s.1 = 1 - (domDigit 0 s.1 + domDigit 1 s.1)) :
    startTerm M ![a, b, g, e, x, y] s =
      sixSum M e fun i j => startTerm (unitM i j) ![a, b, g, 1, x, y] s := by
  simp only [startTerm, sixSum, unitM, Fin.prod_univ_six, Matrix.cons_val, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl, Nat.reduceAdd,
    one_pow]
  rw [h5]
  generalize domDigit 0 s.1 = i at h ⊢
  generalize domDigit 1 s.1 = j at h ⊢
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | (norm_num; try ring)

private theorem startEval_split (M : ℕ → ℕ → ℝ) (a b g e x y : ℝ) : ∀ p : DomPoly,
    massOk p = true → startEval M ![a, b, g, e, x, y] p =
      sixSum M e fun i j => startEval (unitM i j) ![a, b, g, 1, x, y] p
  | [], _ => by simp [startEval_nil, sixSum]
  | s :: p, h => by
    rw [massOk, List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    simp only [startEval_cons]
    rw [startTerm_split M a b g e x y s (Nat.le_of_ble_eq_true h.1.1) (Nat.eq_of_beq_eq_true h.1.2),
      startEval_split M a b g e x y p h.2]
    unfold sixSum
    ring

/-- Linearity in the products of the axis components. -/
private theorem startSum_split (M : ℕ → ℕ → ℝ) (a b g e x y D : ℝ) :
    startSum M ![a, b, g, e, x, y] D =
      sixSum M e fun i j => startSum (unitM i j) ![a, b, g, 1, x, y] D := by
  unfold startSum
  rw [startEval_split M a b g e x y _ massOk₀, startEval_split M a b g e x y _ massOk₁,
    startEval_split M a b g e x y _ massOk₂]
  unfold sixSum
  ring

/-- The averaged integrand in terms of the four functions. -/
theorem startSplit : StartSplit := by
  intro Q₁ Q₂ t m x y h1 h2 hm
  have h1' := h1.ne'
  have h2' := h2.ne'
  have hm' := hm.ne'
  have hS : thirdSq Q₁ Q₂ t = Q₁ ^ 2 + Q₂ ^ 2 - 2 * -(Q₁ * Q₂ * t) := by unfold thirdSq; ring
  have hc (i j : ℕ) : startSum (unitM i j) ![Q₁ ^ 2, Q₂ ^ 2, -(Q₁ * Q₂ * t), 1, x, y]
      (denA (Q₁ ^ 2 + Q₂ ^ 2 - 2 * -(Q₁ * Q₂ * t)) (Q₁ ^ 2) (Q₂ ^ 2) x y) =
      startCoef i j (Q₁ ^ 2) (Q₂ ^ 2) (-(Q₁ * Q₂ * t)) x y := rfl
  rw [startAvg, startPoint, startSum_split, hS]
  simp only [hc, sixSum, startMoment, startA, startB, startO, partA, partB, partO, avgOne, avgTwo]
  generalize startCoef 0 0 _ _ _ _ _ = c00
  generalize startCoef 1 0 _ _ _ _ _ = c10
  generalize startCoef 0 1 _ _ _ _ _ = c01
  generalize startCoef 2 0 _ _ _ _ _ = c20
  generalize startCoef 0 2 _ _ _ _ _ = c02
  generalize startCoef 1 1 _ _ _ _ _ = c11
  field_simp
  ring

end QED.TotalProof.Lbl

end
