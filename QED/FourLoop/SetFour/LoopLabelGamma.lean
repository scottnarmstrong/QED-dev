/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclid
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import QED.TotalProof.LblWordDirac

/-!
# Gamma matrices with up to seven directions

The traces of group IV(b) are needed with `4`, `5`, `6` and `7` directions of the indices. The
matrices here have the size `16` and the index type `Fin 4 × Fin 2 × Fin 2`; the trace is used
with the factor `1 / 4`, so that words in the first four matrices have the same trace as in
`gammaE`.

* `gamma16`: seven matrices, `gammaLast`: one more;
* `gamma16_rel`, `gammaLast_rel`, `gammaLast_sq`: all eight anticommute and have the square `-1`;
* `lift`: the matrices of size `4` inside those of size `16`, with `gamma16_castAdd` and
  `trace_lift`;
* `trace_word_four`: a word in the first four matrices has the trace of the word in `gammaE`;
* `Parity`: matrices that commute or anticommute with `gammaLast`;
* `trace_word_odd`: the trace of a product of an odd number of the seven matrices is `0`.
-/

@[expose] public section

open Matrix Complex
open scoped Kronecker
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB.Labels

/-- Matrices of size `16`. -/
abbrev Mat16 := Matrix (Fin 4 × Fin 2 × Fin 2) (Fin 4 × Fin 2 × Fin 2) ℂ

/-! ### Definitions -/

/-- The chirality, which anticommutes with the four matrices `gammaE`. -/
def chirE : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![-1, -1, 1, 1]

/-- The Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

/-- Four matrices of size `4` which anticommute and have the square `1`. -/
def pauliTwo : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![pauli 0 ⊗ₖ 1, pauli 1 ⊗ₖ 1, pauli 2 ⊗ₖ pauli 0, pauli 2 ⊗ₖ pauli 1]

/-- The eight matrices together. -/
noncomputable def gammaAll : Fin (4 + 4) → Mat16 :=
  Fin.addCases (fun μ => gammaE μ ⊗ₖ 1) fun j => (I • chirE) ⊗ₖ pauliTwo j

/-- **Seven matrices of size `16`** which anticommute and have the square `-1`. The first four
extend `gammaE`. -/
noncomputable def gamma16 (a : Fin 7) : Mat16 := gammaAll a.castSucc

/-- An eighth matrix, which anticommutes with the seven matrices `gamma16`. -/
noncomputable def gammaLast : Mat16 := gammaAll (Fin.last 7)

/-! ### The relations -/

private theorem chirE_mul_gammaE (μ : Fin 4) : chirE * gammaE μ = -(gammaE μ * chirE) := by
  ext i j
  rw [chirE, neg_apply, diagonal_mul, mul_diagonal]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [gammaE, QED.Dirac.gamma]

private theorem chirE_sq : chirE * chirE = 1 := by
  rw [chirE, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem pauli_rel (a b : Fin 3) :
    pauli a * pauli b + pauli b * pauli a = (if a = b then (2 : ℂ) else 0) • 1 := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauli] <;> norm_num

private theorem pauli_sq (a : Fin 3) : pauli a * pauli a = 1 := by
  have h := pauli_rel a a
  rw [ite_eq_left rfl, ← two_smul ℂ (pauli a * pauli a)] at h
  exact smul_right_injective _ two_ne_zero h

private theorem pauli_swap {a b : Fin 3} (h : a ≠ b) :
    pauli a * pauli b = -(pauli b * pauli a) := by
  have h' := pauli_rel a b
  rw [ite_eq_right h, zero_smul] at h'
  exact eq_neg_of_add_eq_zero_left h'

private theorem kron_neg {l m : Type*} (A : Matrix l l ℂ) (B : Matrix m m ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) ∧ A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  constructor <;> ext i j <;> simp

private theorem pauliTwo_sq (a : Fin 4) : pauliTwo a * pauliTwo a = 1 := by
  fin_cases a <;> simp [pauliTwo, ← mul_kronecker_mul, pauli_sq]

private theorem pauliTwo_swap {a b : Fin 4} (h : a ≠ b) :
    pauliTwo a * pauliTwo b = -(pauliTwo b * pauliTwo a) := by
  have h01 := pauli_swap (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := pauli_swap (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := pauli_swap (show (1 : Fin 3) ≠ 2 by decide)
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl h
    | simp [pauliTwo, ← mul_kronecker_mul, h01, h02, h12, (kron_neg _ _).1, (kron_neg _ _).2]

private theorem gammaE_sq (μ : Fin 4) : gammaE μ * gammaE μ = -1 := by
  have h := QED.TotalProof.Lbl.Word.gammaE_anticomm μ μ
  rw [ite_eq_left rfl, ← two_smul ℂ (gammaE μ * gammaE μ)] at h
  refine smul_right_injective _ (two_ne_zero (α := ℂ)) (h.trans ?_)
  simp only [smul_neg, neg_smul]

private theorem gammaE_swap {μ ν : Fin 4} (h : μ ≠ ν) :
    gammaE μ * gammaE ν = -(gammaE ν * gammaE μ) := by
  have h' := QED.TotalProof.Lbl.Word.gammaE_anticomm μ ν
  rw [ite_eq_right h, zero_smul] at h'
  exact eq_neg_of_add_eq_zero_left h'

private theorem gammaAll_left (μ : Fin 4) : gammaAll (Fin.castAdd 4 μ) = gammaE μ ⊗ₖ 1 :=
  Fin.addCases_left (motive := fun _ => Mat16) μ

private theorem gammaAll_right (j : Fin 4) :
    gammaAll (Fin.natAdd 4 j) = (I • chirE) ⊗ₖ pauliTwo j :=
  Fin.addCases_right (motive := fun _ => Mat16) j

private theorem gammaAll_sq (a : Fin (4 + 4)) : gammaAll a * gammaAll a = -1 := by
  refine Fin.addCases (fun μ => ?_) (fun j => ?_) a
  · rw [gammaAll_left, ← mul_kronecker_mul, gammaE_sq, (kron_neg _ _).1, one_mul,
      one_kronecker_one]
  · rw [gammaAll_right, ← mul_kronecker_mul, pauliTwo_sq, smul_mul_smul_comm,
      chirE_sq, I_mul_I, neg_one_smul, (kron_neg _ _).1, one_kronecker_one]

private theorem gammaAll_mixed (μ : Fin 4) (j : Fin 4) :
    gammaAll (Fin.natAdd 4 j) * gammaAll (Fin.castAdd 4 μ) =
      -(gammaAll (Fin.castAdd 4 μ) * gammaAll (Fin.natAdd 4 j)) := by
  rw [gammaAll_left, gammaAll_right, ← mul_kronecker_mul, ← mul_kronecker_mul,
    mul_one, one_mul, smul_mul_assoc, chirE_mul_gammaE, mul_smul_comm, smul_neg, (kron_neg _ _).1]

private theorem gammaAll_swap : ∀ {a b : Fin (4 + 4)}, a ≠ b →
    gammaAll a * gammaAll b = -(gammaAll b * gammaAll a) := by
  intro a b
  refine Fin.addCases (fun μ => ?_) (fun i => ?_) a <;>
    refine Fin.addCases (fun ν => ?_) (fun j => ?_) b <;> intro h
  · rw [gammaAll_left, gammaAll_left, ← mul_kronecker_mul,
      ← mul_kronecker_mul, gammaE_swap fun e => h (congrArg _ e), (kron_neg _ _).1]
  · rw [gammaAll_mixed, neg_neg]
  · exact gammaAll_mixed ν i
  · rw [gammaAll_right, gammaAll_right, ← mul_kronecker_mul,
      ← mul_kronecker_mul, pauliTwo_swap fun e => h (congrArg _ e), (kron_neg _ _).2]

/-- **The seven matrices anticommute and have the square `-1`.** -/
theorem gamma16_rel (a b : Fin 7) :
    gamma16 a * gamma16 b + gamma16 b * gamma16 a = (if a = b then (-2 : ℂ) else 0) • 1 := by
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl, gamma16, gammaAll_sq, neg_smul, two_smul, neg_add]
  · rw [ite_eq_right h, zero_smul, gamma16, gamma16,
      gammaAll_swap fun e => h (Fin.castSucc_injective _ e), neg_add_cancel]

theorem gamma16_sq (a : Fin 7) : gamma16 a * gamma16 a = -1 := gammaAll_sq _

theorem gamma16_swap {a b : Fin 7} (h : a ≠ b) :
    gamma16 a * gamma16 b = -(gamma16 b * gamma16 a) :=
  gammaAll_swap fun e => h (Fin.castSucc_injective _ e)

/-- The eighth matrix anticommutes with the seven. -/
theorem gammaLast_rel (a : Fin 7) : gammaLast * gamma16 a = -(gamma16 a * gammaLast) :=
  gammaAll_swap (Fin.castSucc_lt_last a).ne'

theorem gammaLast_sq : gammaLast * gammaLast = -1 := gammaAll_sq _

/-! ### The matrices of size `4` inside those of size `16` -/

/-- A matrix of size `4` as a matrix of size `16`. -/
noncomputable def lift (A : Matrix (Fin 4) (Fin 4) ℂ) : Mat16 := A ⊗ₖ 1

theorem lift_one : lift 1 = 1 := one_kronecker_one

theorem lift_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) : lift (A * B) = lift A * lift B := by
  rw [lift, lift, lift, ← mul_kronecker_mul, one_mul]

theorem lift_add (A B : Matrix (Fin 4) (Fin 4) ℂ) : lift (A + B) = lift A + lift B :=
  add_kronecker _ _ _

theorem lift_smul (c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) : lift (c • A) = c • lift A :=
  smul_kronecker _ _ _

/-- The first four matrices are `gammaE`. -/
theorem gamma16_castAdd (μ : Fin 4) : gamma16 (Fin.castAdd 3 μ) = lift (gammaE μ) :=
  (congrArg gammaAll (Fin.ext rfl)).trans (gammaAll_left μ)

/-- **The trace** with the factor `1 / 4` is that of the matrices of size `4`. -/
theorem trace_lift (A : Matrix (Fin 4) (Fin 4) ℂ) : 1 / 4 * (lift A).trace = A.trace := by
  rw [lift, trace_kronecker, trace_one]
  norm_num [Fintype.card_prod]
  ring

theorem lift_word (l : List (Fin 4)) :
    (l.map fun μ => gamma16 (Fin.castAdd 3 μ)).prod = lift (l.map gammaE).prod := by
  induction l with
  | nil => exact lift_one.symm
  | cons μ l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih,
      gamma16_castAdd, lift_mul]

/-- **A word in the first four matrices** has the trace of the same word in `gammaE`. -/
theorem trace_word_four (l : List (Fin 4)) :
    1 / 4 * (l.map fun μ => gamma16 (Fin.castAdd 3 μ)).prod.trace =
      (l.map gammaE).prod.trace := by
  rw [lift_word, trace_lift]

/-! ### Odd traces -/

/-- The matrix `M` commutes with `gammaLast` up to the factor `e`: `e = 1` for even matrices and
`e = -1` for odd matrices. -/
def Parity (e : ℂ) (M : Mat16) : Prop := gammaLast * M = e • (M * gammaLast)

namespace Parity

variable {e f : ℂ} {M N : Mat16}

theorem one : Parity 1 1 := by rw [Parity, one_smul, mul_one, one_mul]

theorem gamma (a : Fin 7) : Parity (-1) (gamma16 a) := by
  rw [Parity, neg_one_smul, gammaLast_rel]

theorem mul (hM : Parity e M) (hN : Parity f N) : Parity (e * f) (M * N) := by
  rw [Parity] at *
  rw [← mul_assoc, hM, smul_mul_assoc, mul_assoc, hN, mul_smul_comm, smul_smul, mul_assoc]

theorem add (hM : Parity e M) (hN : Parity e N) : Parity e (M + N) := by
  rw [Parity] at *
  rw [mul_add, hM, hN, ← smul_add, add_mul]

theorem smul (c : ℂ) (hM : Parity e M) : Parity e (c • M) := by
  rw [Parity] at *
  rw [mul_smul_comm, hM, smul_mul_assoc, smul_comm]

theorem word (l : List (Fin 7)) : Parity ((-1) ^ l.length) (l.map gamma16).prod := by
  induction l with
  | nil => simpa using one
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact (gamma a).mul ih

/-- **The trace of an odd matrix is `0`.** -/
theorem trace_eq_zero (h : Parity (-1) M) : M.trace = 0 := by
  have h1 : M = gammaLast * M * gammaLast := by
    rw [h, neg_one_smul, neg_mul, mul_assoc, gammaLast_sq, mul_neg, mul_one, neg_neg]
  have h2 : M.trace = -M.trace := by
    conv_lhs => rw [h1, trace_mul_comm, ← mul_assoc, gammaLast_sq, neg_one_mul, trace_neg]
  exact self_eq_neg.1 h2

end Parity

/-- **The trace of a product of an odd number of the seven matrices is `0`.** -/
theorem trace_word_odd {l : List (Fin 7)} (h : Odd l.length) :
    (l.map gamma16).prod.trace = 0 := by
  have h1 := Parity.word l
  rw [h.neg_one_pow] at h1
  exact h1.trace_eq_zero

end QED.FourLoop.LoopB.Labels

end
