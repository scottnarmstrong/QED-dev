/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGoals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The Gaussian averages of the numerators as polynomials

The cumulants of the five letters are polynomials in five quantities: the two displacements which
complete the square and the three entries of the inverse of the quadratic form. In the same
quantities the sum of the rows of each term of the numerator tables is a short polynomial.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Trace
noncomputable section

/-- The first diagonal entry of the inverse quadratic form. -/
def invP (u : Fin 5 → ℝ) : ℝ := u 1 / det₂ u
/-- The second diagonal entry of the inverse quadratic form. -/
def invQ (u : Fin 5 → ℝ) : ℝ := u 0 / det₂ u
/-- The off-diagonal entry of the inverse quadratic form. -/
def invR (u : Fin 5 → ℝ) : ℝ := -u 2 / det₂ u

variable {u : Fin 5 → ℝ} {k m P Q R : ℝ}

/-- The five quantities belong to the coefficients `u`, whose determinant does not vanish. -/
structure Atoms (u : Fin 5 → ℝ) (k m P Q R : ℝ) : Prop where
  det : det₂ u ≠ 0
  k : k = shift₁ u
  m : m = shift₂ u
  P : P = invP u
  Q : Q = invQ u
  R : R = invR u

theorem atoms (h : det₂ u ≠ 0) :
    Atoms u (shift₁ u) (shift₂ u) (invP u) (invQ u) (invR u) := ⟨h, rfl, rfl, rfl, rfl, rfl⟩

/-- The determinant of the inverse form. -/
theorem Atoms.unit (h : Atoms u k m P Q R) : det₂ u * (P * Q - R ^ 2) = 1 := by
  have h0 := h.det
  rw [h.P, h.Q, h.R, invP, invQ, invR]
  field_simp
  rw [det₂]; ring

theorem Atoms.zero (h : Atoms u k m P Q R) : u 0 = Q * det₂ u := by
  rw [h.Q, invQ, div_mul_cancel₀ _ h.det]
theorem Atoms.one (h : Atoms u k m P Q R) : u 1 = P * det₂ u := by
  rw [h.P, invP, div_mul_cancel₀ _ h.det]
theorem Atoms.two (h : Atoms u k m P Q R) : u 2 = -R * det₂ u := by
  rw [h.R, invR, neg_div, neg_neg, div_mul_cancel₀ _ h.det]
theorem Atoms.three (h : Atoms u k m P Q R) : u 3 = det₂ u * (Q * k - R * m) := by
  have h0 := h.det
  rw [h.Q, h.R, h.k, h.m, invQ, invR, shift₁, shift₂]
  field_simp
  rw [det₂]; ring
theorem Atoms.four (h : Atoms u k m P Q R) : u 4 = det₂ u * (P * m - R * k) := by
  have h0 := h.det
  rw [h.P, h.R, h.k, h.m, invP, invR, shift₁, shift₂]
  field_simp
  rw [det₂]; ring

/-! ### Cumulants -/

theorem first_0 (h : Atoms u k m P Q R) : cum₁ u 0 = -k ^ 2 + 2 * P := by
  have h0 := h.det
  simp only [h.P, h.k, invP, shift₁, cum₁, detD, adjD, adj₂, Matrix.cons_val_zero]
  field_simp
  simp only [det₂]; ring

theorem first_1 (h : Atoms u k m P Q R) : cum₁ u 1 = -m ^ 2 + 2 * Q := by
  have h0 := h.det
  simp only [h.Q, h.m, invQ, shift₂, cum₁, detD, adjD, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  simp only [det₂]; ring

theorem first_2 (h : Atoms u k m P Q R) : cum₁ u 2 = -2 * k * m + 4 * R := by
  have h0 := h.det
  simp only [h.R, h.k, h.m, invR, shift₁, shift₂, cum₁, detD, adjD, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem first_3 (h : Atoms u k m P Q R) : cum₁ u 3 = 2 * k := by
  have h0 := h.det
  simp only [h.k, shift₁, cum₁, detD, adjD, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem first_4 (h : Atoms u k m P Q R) : cum₁ u 4 = 2 * m := by
  have h0 := h.det
  simp only [h.m, shift₂, cum₁, detD, adjD, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_00 (h : Atoms u k m P Q R) :
    cum₂ u 0 0 = -2 * k ^ 2 * P + 2 * P ^ 2 := by
  have h0 := h.det
  simp only [h.P, h.k, invP, shift₁, cum₂, detD, detE, adjD, adjE, adj₂, Matrix.cons_val_zero]
  field_simp
  simp only [det₂]; ring

theorem second_01 (h : Atoms u k m P Q R) :
    cum₂ u 0 1 = -2 * k * m * R + 2 * R ^ 2 := by
  have h0 := h.det
  simp only [h.R, h.k, h.m, invR, shift₁, shift₂, cum₂, detD, detE, adjD, adjE, adj₂,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  simp only [det₂]; ring

theorem second_02 (h : Atoms u k m P Q R) :
    cum₂ u 0 2 = -2 * k * m * P - 2 * k ^ 2 * R + 4 * P * R := by
  have h0 := h.det
  simp only [h.P, h.R, h.k, h.m, invP, invR, shift₁, shift₂, cum₂, detD, detE, adjD, adjE, adj₂,
    Matrix.cons_val_zero, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_03 (h : Atoms u k m P Q R) :
    cum₂ u 0 3 = 2 * k * P := by
  have h0 := h.det
  simp only [h.P, h.k, invP, shift₁, cum₂, detD, detE, adjD, adjE, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_04 (h : Atoms u k m P Q R) :
    cum₂ u 0 4 = 2 * k * R := by
  have h0 := h.det
  simp only [h.R, h.k, invR, shift₁, cum₂, detD, detE, adjD, adjE, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_11 (h : Atoms u k m P Q R) :
    cum₂ u 1 1 = -2 * m ^ 2 * Q + 2 * Q ^ 2 := by
  have h0 := h.det
  simp only [h.Q, h.m, invQ, shift₂, cum₂, detD, detE, adjD, adjE, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  simp only [det₂]; ring

theorem second_12 (h : Atoms u k m P Q R) :
    cum₂ u 1 2 = -2 * k * m * Q - 2 * m ^ 2 * R + 4 * Q * R := by
  have h0 := h.det
  simp only [h.Q, h.R, h.k, h.m, invQ, invR, shift₁, shift₂, cum₂, detD, detE, adjD, adjE, adj₂,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_13 (h : Atoms u k m P Q R) :
    cum₂ u 1 3 = 2 * m * R := by
  have h0 := h.det
  simp only [h.R, h.m, invR, shift₂, cum₂, detD, detE, adjD, adjE, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_14 (h : Atoms u k m P Q R) :
    cum₂ u 1 4 = 2 * m * Q := by
  have h0 := h.det
  simp only [h.Q, h.m, invQ, shift₂, cum₂, detD, detE, adjD, adjE, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_22 (h : Atoms u k m P Q R) :
    cum₂ u 2 2 = -2 * m ^ 2 * P - 2 * k ^ 2 * Q - 4 * k * m * R + 4 * P * Q + 4 * R ^ 2 := by
  have h0 := h.det
  simp only [h.P, h.Q, h.R, h.k, h.m, invP, invQ, invR, shift₁, shift₂, cum₂, detD, detE, adjD,
    adjE, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_23 (h : Atoms u k m P Q R) :
    cum₂ u 2 3 = 2 * m * P + 2 * k * R := by
  have h0 := h.det
  simp only [h.P, h.R, h.k, h.m, invP, invR, shift₁, shift₂, cum₂, detD, detE, adjD, adjE, adj₂,
    Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_24 (h : Atoms u k m P Q R) :
    cum₂ u 2 4 = 2 * k * Q + 2 * m * R := by
  have h0 := h.det
  simp only [h.Q, h.R, h.k, h.m, invQ, invR, shift₁, shift₂, cum₂, detD, detE, adjD, adjE, adj₂,
    Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_33 (h : Atoms u k m P Q R) :
    cum₂ u 3 3 = -2 * P := by
  have h0 := h.det
  simp only [h.P, invP, cum₂, detD, detE, adjD, adjE, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_34 (h : Atoms u k m P Q R) :
    cum₂ u 3 4 = -2 * R := by
  have h0 := h.det
  simp only [h.R, invR, cum₂, detD, detE, adjD, adjE, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem second_44 (h : Atoms u k m P Q R) :
    cum₂ u 4 4 = -2 * Q := by
  have h0 := h.det
  simp only [h.Q, invQ, cum₂, detD, detE, adjD, adjE, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_004 (h : Atoms u k m P Q R) :
    cum₃ u 0 0 4 = 4 * k * P * R := by
  have h0 := h.det
  simp only [h.P, h.R, h.k, invP, invR, shift₁, cum₃, detD, detE, adjD, adjE, adjF, adj₂,
    Matrix.cons_val_zero, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_013 (h : Atoms u k m P Q R) :
    cum₃ u 0 1 3 = 2 * m * P * R + 2 * k * R ^ 2 := by
  have h0 := h.det
  simp only [h.P, h.R, h.k, h.m, invP, invR, shift₁, shift₂, cum₃, detD, detE, adjD, adjE, adjF,
    adj₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_023 (h : Atoms u k m P Q R) :
    cum₃ u 0 2 3 = 2 * m * P ^ 2 + 6 * k * P * R := by
  have h0 := h.det
  simp only [h.P, h.R, h.k, h.m, invP, invR, shift₁, shift₂, cum₃, detD, detE, adjD, adjE, adjF,
    adj₂, Matrix.cons_val_zero, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_024 (h : Atoms u k m P Q R) :
    cum₃ u 0 2 4 = 2 * k * P * Q + 2 * m * P * R + 4 * k * R ^ 2 := by
  have h0 := h.det
  simp only [h.P, h.Q, h.R, h.k, h.m, invP, invQ, invR, shift₁, shift₂, cum₃, detD, detE, adjD,
    adjE, adjF, adj₂, Matrix.cons_val_zero, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_033 (h : Atoms u k m P Q R) :
    cum₃ u 0 3 3 = -2 * P ^ 2 := by
  have h0 := h.det
  simp only [h.P, invP, cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_034 (h : Atoms u k m P Q R) :
    cum₃ u 0 3 4 = -2 * P * R := by
  have h0 := h.det
  simp only [h.P, h.R, invP, invR, cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_044 (h : Atoms u k m P Q R) :
    cum₃ u 0 4 4 = -2 * R ^ 2 := by
  have h0 := h.det
  simp only [h.R, invR, cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_133 (h : Atoms u k m P Q R) :
    cum₃ u 1 3 3 = -2 * R ^ 2 := by
  have h0 := h.det
  simp only [h.R, invR, cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_134 (h : Atoms u k m P Q R) :
    cum₃ u 1 3 4 = -2 * Q * R := by
  have h0 := h.det
  simp only [h.Q, h.R, invQ, invR, cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_144 (h : Atoms u k m P Q R) :
    cum₃ u 1 4 4 = -2 * Q ^ 2 := by
  have h0 := h.det
  simp only [h.Q, invQ, cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_233 (h : Atoms u k m P Q R) :
    cum₃ u 2 3 3 = -4 * P * R := by
  have h0 := h.det
  simp only [h.P, h.R, invP, invR, cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_234 (h : Atoms u k m P Q R) :
    cum₃ u 2 3 4 = -2 * P * Q - 2 * R ^ 2 := by
  have h0 := h.det
  simp only [h.P, h.Q, h.R, invP, invQ, invR, cum₃, detD, detE, adjD, adjE, adjF, adj₂,
    Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_244 (h : Atoms u k m P Q R) :
    cum₃ u 2 4 4 = -4 * Q * R := by
  have h0 := h.det
  simp only [h.Q, h.R, invQ, invR, cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_333 (h : Atoms u k m P Q R) :
    cum₃ u 3 3 3 = 0 := by
  have h0 := h.det
  simp only [cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_334 (h : Atoms u k m P Q R) :
    cum₃ u 3 3 4 = 0 := by
  have h0 := h.det
  simp only [cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_344 (h : Atoms u k m P Q R) :
    cum₃ u 3 4 4 = 0 := by
  have h0 := h.det
  simp only [cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

theorem third_444 (h : Atoms u k m P Q R) :
    cum₃ u 4 4 4 = 0 := by
  have h0 := h.det
  simp only [cum₃, detD, detE, adjD, adjE, adjF, adj₂, Matrix.cons_val]
  field_simp
  simp only [det₂]; ring

/-! ### The rows of the tables -/

/-- The Gaussian average of the numerator of one term. -/
def weight (T : Term) (u : Fin 5 → ℝ) : ℝ := (T.rows.map fun r => (r.1 : ℝ) * moment r.2 u).sum

theorem symbol_eq (G : List Term) (p : Fin 5 → ℝ) : symbol G p =
    (G.map fun T => load T p * weight T (coefficient p)).sum / det₂ (coefficient p) ^ 2 := by
  refine congrArg (· / _) (congrArg List.sum (List.map_congr_left fun T _ => ?_))
  rw [weight, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun r _ => by ring)

theorem ladder_0 (h : Atoms u k m P Q R) :
    weight (ladderTerms[0]) u = -6 * k ^ 2 * m - 6 * k * m ^ 2 - 2 * m ^ 2 * P - 2 * k ^ 2 * Q + 4
      * k * m * R + 4 * k ^ 2 + 16 * k * m + 4 * m ^ 2 + 6 * m * P + 2 * k * Q + 12 * k * R + 16 *
      m * R - 4 * k - 4 * m - 12 * R := by
  simp only [weight, ladderTerms, List.getElem_cons_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, moment, first_0 h, first_1 h, first_2 h, first_3 h, first_4 h,
    second_01 h, second_04 h, second_13 h, second_22 h, second_23 h, second_24 h, second_33 h,
    second_34 h, second_44 h, third_044 h, third_133 h, third_234 h]
  push_cast
  ring

theorem self_0 (h : Atoms u k m P Q R) :
    weight (selfRaw[0]) u = -2 * k ^ 4 - 2 * k ^ 3 * m + 8 * k ^ 3 + 3 * k ^ 2 * m + 8 * k ^ 2 * P
      - 2 * k * m * P + 10 * k ^ 2 * R - 6 * k ^ 2 - 2 * k * m - 16 * k * P + m * P - 10 * k * R +
      8 * P := by
  simp only [weight, selfRaw, List.getElem_cons_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, moment, first_0 h, first_2 h, first_3 h, first_4 h, second_00 h, second_02 h,
    second_03 h, second_04 h, second_23 h, second_33 h, second_34 h, third_033 h, third_034 h,
    third_233 h, third_333 h]
  push_cast
  ring

theorem self_1 (h : Atoms u k m P Q R) :
    weight (selfRaw[1]) u = -k ^ 2 * m * P + k ^ 3 * R + 2 * k * m * P + 3 * m * P ^ 2 - 3 * k ^ 2
      * R - 3 * k * P * R + 2 * k * R + 3 * P * R := by
  simp only [weight, selfRaw, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, moment,
    first_0 h, first_2 h, first_3 h, first_4 h, second_00 h, second_02 h, second_03 h, second_04
      h, second_23 h, second_33 h, second_34 h, third_004 h, third_023 h, third_034 h, third_233
      h, third_334 h]
  push_cast
  ring

theorem self_2 (h : Atoms u k m P Q R) :
    weight (selfRaw[2]) u = -k ^ 2 * m * P + k ^ 3 * Q + k ^ 3 * R - k ^ 2 * m * R + 2 * k * m * P
      + 3 * m * P ^ 2 - 3 * k ^ 2 * Q - 3 * k * P * Q - 3 * k ^ 2 * R + 2 * k * m * R - 3 * k * P
      * R + 3 * m * P * R + 2 * k * Q + 3 * P * Q + 2 * k * R + 3 * P * R := by
  simp only [weight, selfRaw, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, moment,
    first_0 h, first_1 h, first_2 h, first_3 h, first_4 h, second_00 h, second_01 h, second_02 h,
      second_03 h, second_04 h, second_13 h, second_23 h, second_24 h, second_33 h, second_34 h,
      second_44 h, third_004 h, third_013 h, third_023 h, third_024 h, third_034 h, third_044 h,
      third_133 h, third_233 h, third_234 h, third_334 h, third_344 h]
  push_cast
  ring

theorem corner_0 (h : Atoms u k m P Q R) :
    weight (cornerTerms[0]) u = 2 * k ^ 3 * m + 2 * k ^ 2 * m ^ 2 - k ^ 3 - 4 * k ^ 2 * m - 2 * k
      * m ^ 2 + 2 * k * m * P + 2 * m ^ 2 * P - 2 * k ^ 2 * Q - 10 * k ^ 2 * R - 8 * k * m * R - 5
      * k * P - 5 * m * P + 2 * k * Q + 9 * k * R + 4 * m * R + 4 * P := by
  simp only [weight, cornerTerms, List.getElem_cons_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, moment, first_0 h, first_1 h, first_2 h, first_3 h, first_4 h,
    second_01 h, second_02 h, second_03 h, second_04 h, second_13 h, second_22 h, second_23 h,
    second_24 h, second_33 h, second_34 h, second_44 h, third_034 h, third_044 h, third_233 h,
    third_234 h, third_333 h, third_334 h]
  push_cast
  ring

theorem corner_1 (h : Atoms u k m P Q R) :
    weight (cornerTerms[1]) u = -k ^ 2 * P - 2 * k ^ 2 * Q - 3 * k ^ 2 * R + 2 * k * P + 3 * P ^ 2
      + 4 * k * Q + P * Q + 6 * k * R + 9 * P * R + 5 * R ^ 2 := by
  simp only [weight, cornerTerms, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, moment,
    first_0 h, first_1 h, first_2 h, first_3 h, first_4 h, second_00 h, second_01 h, second_02 h,
      second_03 h, second_04 h, second_13 h, second_22 h, second_23 h, second_24 h, second_33 h,
      second_34 h, second_44 h, third_033 h, third_034 h, third_044 h, third_133 h, third_234 h,
      third_333 h, third_334 h, third_344 h]
  push_cast
  ring

theorem corner_2 (h : Atoms u k m P Q R) :
    weight (cornerTerms[2]) u = -2 * k ^ 2 * Q - k ^ 2 * R + 4 * k * Q + P * Q + 2 * k * R + 3 * P
      * R + 5 * R ^ 2 := by
  simp only [weight, cornerTerms, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, moment,
    first_0 h, first_1 h, first_2 h, first_3 h, first_4 h, second_01 h, second_02 h, second_03 h,
      second_04 h, second_13 h, second_22 h, second_23 h, second_24 h, second_33 h, second_34 h,
      second_44 h, third_034 h, third_044 h, third_133 h, third_234 h, third_334 h, third_344 h]
  push_cast
  ring

theorem cross_0 (h : Atoms u k m P Q R) :
    weight (crossTerms[0]) u = 4 * k ^ 3 * m + 8 * k ^ 2 * m ^ 2 + 4 * k * m ^ 3 - 3 * k ^ 3 - 19
      * k ^ 2 * m - 19 * k * m ^ 2 - 3 * m ^ 3 - 4 * k * m * P - 4 * m ^ 2 * P - 4 * k ^ 2 * Q - 4
      * k * m * Q - 12 * k ^ 2 * R - 24 * k * m * R - 12 * m ^ 2 * R + 6 * k ^ 2 + 20 * k * m + 6
      * m ^ 2 + k * P + 6 * m * P + 6 * k * Q + m * Q + 27 * k * R + 27 * m * R - 4 * k - 4 * m -
      2 * P - 2 * Q - 16 * R := by
  simp only [weight, crossTerms, List.getElem_cons_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, moment, first_0 h, first_1 h, first_2 h, first_3 h, first_4 h,
    second_02 h, second_03 h, second_04 h, second_12 h, second_13 h, second_14 h, second_22 h,
    second_23 h, second_24 h, second_33 h, second_34 h, second_44 h, third_233 h, third_234 h,
    third_244 h, third_333 h, third_334 h, third_344 h, third_444 h]
  push_cast
  ring

theorem cross_1 (h : Atoms u k m P Q R) :
    weight (crossTerms[1]) u = -k ^ 2 * P - 2 * k * m * P - m ^ 2 * P + k ^ 2 * R + 2 * k * m * R
      + m ^ 2 * R + 2 * k * P + 2 * m * P + 3 * P ^ 2 - 2 * P * Q - 2 * k * R - 2 * m * R + 3 * P
      * R - 3 * Q * R - R ^ 2 := by
  simp only [weight, crossTerms, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, moment,
    first_0 h, first_1 h, first_2 h, first_3 h, first_4 h, second_00 h, second_01 h, second_02 h,
      second_03 h, second_04 h, second_12 h, second_13 h, second_14 h, second_22 h, second_23 h,
      second_24 h, second_33 h, second_34 h, second_44 h, third_033 h, third_034 h, third_044 h,
      third_133 h, third_134 h, third_233 h, third_234 h, third_333 h, third_344 h]
  push_cast
  ring

theorem cross_2 (h : Atoms u k m P Q R) :
    weight (crossTerms[2]) u = -k ^ 2 * Q - 2 * k * m * Q - m ^ 2 * Q + k ^ 2 * R + 2 * k * m * R
      + m ^ 2 * R + 2 * k * Q + 2 * m * Q - 2 * P * Q + 3 * Q ^ 2 - 2 * k * R - 2 * m * R - 3 * P
      * R + 3 * Q * R - R ^ 2 := by
  simp only [weight, crossTerms, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, moment,
    first_0 h, first_1 h, first_2 h, first_3 h, first_4 h, second_01 h, second_02 h, second_03 h,
      second_04 h, second_11 h, second_12 h, second_13 h, second_14 h, second_22 h, second_23 h,
      second_24 h, second_33 h, second_34 h, second_44 h, third_034 h, third_044 h, third_133 h,
      third_134 h, third_144 h, third_234 h, third_244 h, third_334 h, third_444 h]
  push_cast
  ring

end
end QED.ChainPilot.Twin.Space.Trace
end
