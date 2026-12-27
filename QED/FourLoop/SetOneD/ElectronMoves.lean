/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronSymmetry
public import QED.FourLoop.SetOneD.ElectronSubtract
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The symmetries of the words with two photons

* `classStatement`: every word is a move of one of the 8 words `classWords`.
* `Relines`: two tables of nine lines that differ by a permutation and signs of the lines and by an
  integral change of the loop momenta, with a shift by the external momentum. The covariances, means
  and the rate are then the same up to the signs (`Relines.cov_eq`, `mean_eq`, `rad_eq`).
* `moveStatement`: a move gives the same density. The lines and the trace tables are compared by
  the kernel (`move_rows`, `move_ext`, `move_codes`).
* `word_class`: every word has the density of one of the 8 words, with permuted parameters.
* `transferStatement`: integrals and majorants are carried from one word to the other.
-/

@[expose] public section

open MeasureTheory Set Matrix
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

theorem move_mem : ∀ w ∈ loopWords 2 0, ∀ g : Move, g.word w ∈ loopWords 2 0 := by
  decide +kernel

theorem classStatement : ClassStatement := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-! ### Lines and loop momenta -/

section Lines

variable (L L' : Fin 9 → Fin 3 → ℤ) (e e' : Fin 9 → ℤ) (β : Fin 9 → ℝ)

/-- The line `i` of `L'`, `e'` is the line `S i` of `L`, `e` with the sign `s i`, after the change
`T` of the loop momenta and their shift by `a` times the external momentum. -/
structure Relines (S : Fin 9 → Fin 9) (s : Fin 9 → ℤ) (T Ti : Matrix (Fin 3) (Fin 3) ℤ)
    (a : Fin 3 → ℤ) : Prop where
  inj : Function.Injective S
  sign : ∀ i, s i * s i = 1
  row : ∀ i c, L' i c = s i * ∑ b, L (S i) b * T b c
  ext : ∀ i, e' i = s i * (e (S i) + ∑ b, L (S i) b * a b)
  unit : T * Ti = 1

/-- The table of the lines as a real matrix. -/
def rowMat : Matrix (Fin 9) (Fin 3) ℝ := Matrix.of fun i a => (L i a : ℝ)

/-- The coefficients of the external momentum as a real vector. -/
def extVec : Fin 9 → ℝ := fun i => (e i : ℝ)

theorem gMat_rows : gMat L β = (rowMat L)ᵀ * diagonal β * rowMat L := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [gMat, Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply, rowMat]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gVec_rows : gVec L e β = (rowMat L)ᵀ *ᵥ (diagonal β *ᵥ extVec e) := by
  ext a
  simp only [gVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, rowMat, Matrix.of_apply,
    extVec, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cov_rows (i j : Fin 9) :
    cov L β i j = 1 / 2 * (rowMat L * (gMat L β)⁻¹ * (rowMat L)ᵀ) i j := by
  simp only [cov, gC, gU, Matrix.mul_apply, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv',
    smul_eq_mul, Matrix.transpose_apply, rowMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [div_eq_mul_inv, mul_inv]
  ring

theorem mean_rows : mean L e β =
    extVec e - rowMat L *ᵥ ((gMat L β)⁻¹ *ᵥ gVec L e β) := by
  funext i
  simp only [mean, gS, gU, Pi.sub_apply, extVec, Matrix.inv_def, Matrix.smul_mulVec,
    Ring.inverse_eq_inv', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rowMat, Matrix.of_apply, div_eq_mul_inv]
  ring

variable {L L' e e' β}

/-- The mean is orthogonal to the lines. -/
theorem mean_orth (hA : IsUnit (gMat L β).det) :
    (rowMat L)ᵀ *ᵥ (diagonal β *ᵥ mean L e β) = 0 := by
  rw [mean_rows, Matrix.mulVec_sub, Matrix.mulVec_sub, ← gVec_rows, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← gMat_rows, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec, sub_self]

/-- The rate as a scalar product with the mean. -/
theorem rad_mean : rad L e β = (diagonal β *ᵥ extVec e) ⬝ᵥ mean L e β := by
  have h : gF L e β / gU L β = (diagonal β *ᵥ extVec e) ⬝ᵥ
      (rowMat L *ᵥ ((gMat L β)⁻¹ *ᵥ gVec L e β)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← gVec_rows, gF, gU, Matrix.inv_def,
      Matrix.smul_mulVec, dotProduct_smul, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
  rw [mean_rows, dotProduct_sub, ← h, rad]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal, extVec]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The permutation of the lines with signs. -/
def signMat (S : Fin 9 → Fin 9) (s : Fin 9 → ℤ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j => if j = S i then (s i : ℝ) else 0

theorem signMat_mulVec (S : Fin 9 → Fin 9) (s : Fin 9 → ℤ) (x : Fin 9 → ℝ) (i : Fin 9) :
    (signMat S s *ᵥ x) i = s i * x (S i) := by
  simp [signMat, Matrix.mulVec, dotProduct]

theorem signMat_mul {n : Type*} (S : Fin 9 → Fin 9) (s : Fin 9 → ℤ) (M : Matrix (Fin 9) n ℝ)
    (i : Fin 9) (j : n) : (signMat S s * M) i j = s i * M (S i) j := by
  simp [signMat, Matrix.mul_apply]

theorem mul_signMat {n : Type*} (S : Fin 9 → Fin 9) (s : Fin 9 → ℤ) (M : Matrix n (Fin 9) ℝ)
    (i : n) (j : Fin 9) : (M * (signMat S s)ᵀ) i j = M i (S j) * s j := by
  simp [signMat, Matrix.mul_apply]

namespace Relines

variable {S : Fin 9 → Fin 9} {s : Fin 9 → ℤ} {T Ti : Matrix (Fin 3) (Fin 3) ℤ} {a : Fin 3 → ℤ}
  (h : Relines L L' e e' S s T Ti a)

include h

theorem sq (i : Fin 9) : (s i : ℝ) * s i = 1 := by exact_mod_cast h.sign i

theorem orth : (signMat S s)ᵀ * signMat S s = 1 := by
  rw [mul_eq_one_comm]
  ext i j
  rw [signMat_mul, Matrix.transpose_apply, signMat, Matrix.of_apply, Matrix.one_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp [h.sq]
  · rw [ite_eq_right fun e => hij (h.inj e), ite_eq_right hij, mul_zero]

theorem rows : rowMat L' = signMat S s * (rowMat L * T.map (Int.cast : ℤ → ℝ)) := by
  ext i c
  rw [signMat_mul, rowMat, Matrix.of_apply, h.row]
  simp [Matrix.mul_apply, rowMat]

theorem exts : extVec e' =
    signMat S s *ᵥ (extVec e + rowMat L *ᵥ fun b => (a b : ℝ)) := by
  funext i
  rw [signMat_mulVec, extVec, h.ext]
  simp [Matrix.mulVec, dotProduct, rowMat, extVec]

theorem diag : diagonal (β ∘ S) = signMat S s * diagonal β * (signMat S s)ᵀ := by
  ext i j
  rw [mul_signMat, signMat_mul, Matrix.diagonal_apply, Matrix.diagonal_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [ite_true, Function.comp_apply]
    linear_combination -(β (S i)) * h.sq i
  · rw [ite_eq_right hij, ite_eq_right fun e => hij (h.inj e)]
    ring

theorem undo (x : Fin 9 → ℝ) : (signMat S s)ᵀ *ᵥ (signMat S s *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, h.orth, Matrix.one_mulVec]

theorem diag_ext : diagonal (β ∘ S) *ᵥ extVec e' = signMat S s *ᵥ
    (diagonal β *ᵥ (extVec e + rowMat L *ᵥ fun b => (a b : ℝ))) := by
  rw [h.diag, h.exts, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h.undo]

theorem changes : T.map (Int.cast : ℤ → ℝ) * Ti.map (Int.cast : ℤ → ℝ) = 1 := by
  have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M.map (Int.castRingHom ℝ)) h.unit
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this

theorem gMat_eq : gMat L' (β ∘ S) =
    (T.map (Int.cast : ℤ → ℝ))ᵀ * gMat L β * T.map (Int.cast : ℤ → ℝ) := by
  rw [gMat_rows, gMat_rows, h.rows, h.diag]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (signMat S s) (diagonal β * _), h.orth, Matrix.one_mul,
    ← Matrix.mul_assoc _ (signMat S s) (rowMat L * _), h.orth, Matrix.one_mul]

theorem gU_sq : gU L' (β ∘ S) = gU L β := by
  have h1 : T.det * T.det = 1 := by
    have : IsUnit T.det := IsUnit.of_mul_eq_one Ti.det (by rw [← Matrix.det_mul, h.unit,
      Matrix.det_one])
    exact Int.isUnit_mul_self this
  have h2 : (T.map (Int.cast : ℤ → ℝ)).det = (T.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det T).symm
  rw [gU, gU, h.gMat_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h2]
  have h3 : (T.det : ℝ) * T.det = 1 := by exact_mod_cast h1
  linear_combination (gMat L β).det * h3

theorem inv_eq : (gMat L' (β ∘ S))⁻¹ =
    Ti.map (Int.cast : ℤ → ℝ) * (gMat L β)⁻¹ * (Ti.map (Int.cast : ℤ → ℝ))ᵀ := by
  have h1 : (T.map (Int.cast : ℤ → ℝ))⁻¹ = Ti.map (Int.cast : ℤ → ℝ) :=
    Matrix.inv_eq_right_inv h.changes
  rw [h.gMat_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, h1,
    Matrix.mul_assoc]

theorem cov_eq (i j : Fin 9) :
    cov L' (β ∘ S) i j = s i * s j * cov L β (S i) (S j) := by
  have key : rowMat L' * (gMat L' (β ∘ S))⁻¹ * (rowMat L')ᵀ =
      signMat S s * (rowMat L * (gMat L β)⁻¹ * (rowMat L)ᵀ) * (signMat S s)ᵀ := by
    rw [h.inv_eq, h.rows]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T.map _) (Ti.map _), h.changes, Matrix.one_mul,
      ← Matrix.mul_assoc (Ti.map _)ᵀ (T.map _)ᵀ, ← Matrix.transpose_mul, h.changes,
      Matrix.transpose_one, Matrix.one_mul]
  rw [cov_rows, cov_rows, key, mul_signMat, signMat_mul]
  ring

theorem means (hA : IsUnit (gMat L β).det) :
    mean L' e' (β ∘ S) = signMat S s *ᵥ mean L e β := by
  have hv : gVec L' e' (β ∘ S) = (T.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ
      (gVec L e β + gMat L β *ᵥ fun b => (a b : ℝ)) := by
    rw [gVec_rows, h.diag_ext, h.rows, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, h.undo,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
      ← gVec_rows, gMat_rows]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hi : (gMat L' (β ∘ S))⁻¹ *ᵥ gVec L' e' (β ∘ S) = Ti.map (Int.cast : ℤ → ℝ) *ᵥ
      ((gMat L β)⁻¹ *ᵥ gVec L e β + fun b => (a b : ℝ)) := by
    rw [hv, h.inv_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul, h.changes,
      Matrix.transpose_one, Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec _ _ (gMat L β), Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  rw [mean_rows, mean_rows, hi, h.exts, h.rows, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc, h.changes, Matrix.mul_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub,
    Matrix.mulVec_add]
  congr 1
  abel

theorem mean_eq (hA : IsUnit (gMat L β).det) (i : Fin 9) :
    mean L' e' (β ∘ S) i = s i * mean L e β (S i) := by
  rw [h.means hA, signMat_mulVec]

theorem rad_eq (hA : IsUnit (gMat L β).det) : rad L' e' (β ∘ S) = rad L e β := by
  have e2 (x y : Fin 9 → ℝ) : (signMat S s *ᵥ x) ⬝ᵥ (signMat S s *ᵥ y) = x ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.undo]
  have e3 (x : Fin 9 → ℝ) :
      (diagonal β *ᵥ x) ⬝ᵥ mean L e β = x ⬝ᵥ (diagonal β *ᵥ mean L e β) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : (rowMat L *ᵥ fun b => (a b : ℝ)) ⬝ᵥ (diagonal β *ᵥ mean L e β) = 0 := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, mean_orth hA, dotProduct_zero]
  rw [rad_mean, rad_mean, h.means hA, h.diag_ext, e2, Matrix.mulVec_add, add_dotProduct,
    e3 (rowMat L *ᵥ _), e4, add_zero]

end Relines

end Lines

/-! ### The lines of a moved word -/

/-- The permutation of the nine lines. -/
def lineOf (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 2)) (i : Fin 9) : Fin 9 :=
  if h : (i : ℕ) < 6 then (σ ⟨i, h⟩).castLE (by norm_num)
  else if h' : (i : ℕ) < 8 then ⟨6 + τ ⟨i - 6, by omega⟩, by omega⟩ else 8

theorem lineParam_move (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 2)) (t : Fin 2 → ℝ)
    (α : Fin 6 → ℝ) : lineParam (t ∘ τ) (α ∘ σ) = lineParam t α ∘ lineOf σ τ := by
  have h1 (k : Fin 6) : lineParam t α (k.castLE (by norm_num)) = α k := by
    fin_cases k <;> rfl
  have h2 (j : Fin 2) : lineParam t α ⟨6 + j, by omega⟩ = t j := by
    fin_cases j <;> rfl
  funext i
  fin_cases i
  · exact (h1 (σ 0)).symm
  · exact (h1 (σ 1)).symm
  · exact (h1 (σ 2)).symm
  · exact (h1 (σ 3)).symm
  · exact (h1 (σ 4)).symm
  · exact (h1 (σ 5)).symm
  · exact (h2 (τ 0)).symm
  · exact (h2 (τ 1)).symm
  · rfl

namespace Move

variable (g : Move) (w : List (Letter 2))

/-- The sign of the electron lines: a rotation or a reversal exchanges the lines that carry the
external momentum with those that do not. -/
def side : ℤ := if g.turn = g.back then 1 else -1

/-- `1` if the photon `j` of the moved word connects the two sides of the loop that are exchanged by
the rotation. -/
def crosses (j : Fin 2) : ℤ :=
  if g.turn then openAt (w.take (w.idxOf .leg)) (g.photon j) else 0

/-- The sign of the momentum of the photon `j`. -/
def lightSign (j : Fin 2) : ℤ := if g.crosses w j = 1 then -g.side else g.side

/-- The signs of the nine lines. -/
def sign : Fin 9 → ℤ := fun i =>
  if (i : ℕ) < 6 then g.side else if (i : ℕ) = 6 then g.lightSign w 0
  else if (i : ℕ) = 7 then g.lightSign w 1 else 1

/-- The change of the loop momenta. -/
def change : Matrix (Fin 3) (Fin 3) ℤ :=
  let u (j : Fin 2) : ℤ := g.lightSign w j
  let c (j : Fin 2) : ℤ := g.side * g.crosses w j
  if g.swap then !![g.side, c 0, c 1; 0, 0, u 1; 0, u 0, 0]
  else !![g.side, c 0, c 1; 0, u 0, 0; 0, 0, u 1]

/-- Its inverse. -/
def changeInv : Matrix (Fin 3) (Fin 3) ℤ :=
  let u (j : Fin 2) : ℤ := g.lightSign w j
  let c (j : Fin 2) : ℤ := -(g.crosses w j * u j)
  if g.swap then !![g.side, c 1, c 0; 0, 0, u 0; 0, u 1, 0]
  else !![g.side, c 0, c 1; 0, u 0, 0; 0, 0, u 1]

/-- The shift of the loop momenta. -/
def shift : Fin 3 → ℤ := ![if g.turn = g.back then 0 else -1, 0, 0]

end Move

/-- The permutation of the lines of a moved word is one to one, and the signs are `1` or `-1`. -/
theorem move_perm : ∀ w ∈ loopWords 2 0, ∀ g : Move,
    (∀ i j, lineOf (g.line w) g.photon i = lineOf (g.line w) g.photon j → i = j) ∧
      ∀ i, g.sign w i * g.sign w i = 1 := by
  decide +kernel

/-- **The loop momenta in the lines of a moved word.** -/
theorem move_rows : ∀ w ∈ loopWords 2 0, ∀ g : Move, ∀ i c, lineRow (g.word w) i c =
    g.sign w i * ∑ b, lineRow w (lineOf (g.line w) g.photon i) b * g.change w b c := by
  decide +kernel

/-- **The external momentum in the lines of a moved word.** -/
theorem move_ext : ∀ w ∈ loopWords 2 0, ∀ g : Move, ∀ i, lineExt (g.word w) i =
    g.sign w i * (lineExt w (lineOf (g.line w) g.photon i) +
      ∑ b, lineRow w (lineOf (g.line w) g.photon i) b * g.shift b) := by
  decide +kernel

theorem move_unit : ∀ w ∈ loopWords 2 0, ∀ g : Move, ∀ a b,
    ∑ c, g.change w a c * g.changeInv w c b = if a = b then 1 else 0 := by
  decide +kernel

theorem move_relines {w : List (Letter 2)} (hw : w ∈ loopWords 2 0) (g : Move) :
    Relines (lineRow w) (lineRow (g.word w)) (lineExt w) (lineExt (g.word w))
      (lineOf (g.line w) g.photon) (g.sign w) (g.change w) (g.changeInv w) g.shift := by
  obtain ⟨h1, h2⟩ := move_perm w hw g
  refine ⟨fun i j => h1 i j, h2, move_rows w hw g, move_ext w hw g, Matrix.ext fun a b => ?_⟩
  rw [Matrix.mul_apply, move_unit w hw g, Matrix.one_apply]

/-! ### The trace tables -/

/-- The order of the pairs. -/
abbrev pairLe (p q : Fin 9 × Fin 9) : Prop :=
  9 * (p.1 : ℕ) + (p.2 : ℕ) ≤ 9 * (q.1 : ℕ) + (q.2 : ℕ)

/-- A pair with its smaller line first. -/
def orderPair (p : Fin 9 × Fin 9) : Fin 9 × Fin 9 := if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Inserts a pair into a sorted list. -/
def insertPair (p : Fin 9 × Fin 9) : List (Fin 9 × Fin 9) → List (Fin 9 × Fin 9)
  | [] => [p]
  | q :: Q => if pairLe p q then p :: q :: Q else q :: insertPair p Q

/-- Sorts a list of pairs. -/
def sortPairs : List (Fin 9 × Fin 9) → List (Fin 9 × Fin 9)
  | [] => []
  | p :: P => insertPair p (sortPairs P)

theorem insertPair_perm (p : Fin 9 × Fin 9) (P : List (Fin 9 × Fin 9)) :
    (insertPair p P).Perm (p :: P) := by
  induction P with
  | nil => exact .refl _
  | cons q Q ih =>
    rw [insertPair]
    split
    · exact .refl _
    · exact (ih.cons q).trans (.swap p q Q)

theorem sortPairs_perm (P : List (Fin 9 × Fin 9)) : (sortPairs P).Perm P := by
  induction P with
  | nil => exact .refl _
  | cons p P ih => exact (insertPair_perm p _).trans (ih.cons p)

/-- A product of scalar products in a normal form. -/
def normal (P : List (Fin 9 × Fin 9)) : List (Fin 9 × Fin 9) := sortPairs (P.map orderPair)

/-- A number for each product. -/
def pairCode : List (Fin 9 × Fin 9) → ℕ
  | [] => 0
  | p :: P => 1 + 9 * p.1 + p.2 + 82 * pairCode P

theorem pairCode_injective : Function.Injective pairCode := by
  intro P
  induction P with
  | nil =>
    rintro (_ | ⟨q, Q⟩) h
    · rfl
    · simp only [pairCode] at h
      omega
  | cons p P ih =>
    rintro (_ | ⟨q, Q⟩) h
    · simp only [pairCode] at h
      omega
    · simp only [pairCode] at h
      have h0 : 9 * (p.1 : ℕ) + p.2 = 9 * (q.1 : ℕ) + q.2 := by omega
      have h1 : p.1 = q.1 := Fin.ext (by omega)
      have h2 : p.2 = q.2 := Fin.ext (by omega)
      rw [Prod.ext h1 h2, ih (show pairCode P = pairCode Q by omega)]

theorem move_codes : ∀ w ∈ loopWords 2 0, ∀ g : Move,
    ((traceTable (g.word w)).map fun r =>
      (r.1, pairCode (normal (r.2.map (Prod.map (lineOf (g.line w) g.photon)
        (lineOf (g.line w) g.photon)))))).Perm
      ((traceTable w).map fun r => (r.1, pairCode (normal r.2))) := by
  decide +kernel

/-- **The trace table of a moved word** is that of the word with the lines permuted. -/
theorem move_table {w : List (Letter 2)} (hw : w ∈ loopWords 2 0) (g : Move) :
    ((traceTable (g.word w)).map fun r =>
      (r.1, normal (r.2.map (Prod.map (lineOf (g.line w) g.photon)
        (lineOf (g.line w) g.photon))))).Perm
      ((traceTable w).map fun r => (r.1, normal r.2)) := by
  have hi : Function.Injective (Prod.map id pairCode :
      ℤ × List (Fin 9 × Fin 9) → ℤ × ℕ) := Function.injective_id.prodMap pairCode_injective
  rw [← List.map_perm_map_iff hi, List.map_map, List.map_map]
  exact move_codes w hw g

section Coefficients

variable {c c' : Fin 9 → Fin 9 → ℝ} {m m' : Fin 9 → ℝ}

theorem pairCoeff_order (hc : ∀ i j, c i j = c j i) {P : List (Fin 9 × Fin 9)}
    (hP : P.length ≤ 3) : pairCoeff c m (P.map orderPair) = pairCoeff c m P := by
  match P with
  | [] => rfl
  | [p] =>
    simp only [List.map_cons, List.map_nil, orderPair]
    split
    · rfl
    · simp only [pairCoeff, hc p.2 p.1, mul_comm (m p.2)]
  | [p, q] =>
    funext k
    simp only [List.map_cons, List.map_nil, orderPair]
    split <;> split <;> fin_cases k <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, pairCoeff,
        linkFree, linkMean, hc p.2 p.1, hc q.2 q.1] <;> ring
  | [p, q, r] =>
    funext k
    simp only [List.map_cons, List.map_nil, orderPair]
    split <;> split <;> split <;> fin_cases k <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, pairCoeff,
        linkFree, linkMean, circle, chain, hc p.2 p.1, hc q.2 q.1, hc r.2 r.1,
        hc q.1 p.1, hc q.1 p.2, hc q.2 p.1, hc q.2 p.2, hc r.1 p.1, hc r.1 p.2, hc r.2 p.1,
        hc r.2 p.2, hc r.1 q.1, hc r.1 q.2, hc r.2 q.1, hc r.2 q.2] <;> ring
  | _ :: _ :: _ :: _ :: _ => exact absurd hP (by
    simp only [List.length_cons]; omega)

theorem pairCoeff_perm (hc : ∀ i j, c i j = c j i) {P Q : List (Fin 9 × Fin 9)}
    (hP : P.length ≤ 3) (h : Q.Perm P) : pairCoeff c m Q = pairCoeff c m P := by
  rw [← List.mem_permutations'] at h
  match P with
  | [] => simp at h; rw [h]
  | [p] => simp at h; rw [h]
  | [p, q] =>
    simp at h
    rcases h with rfl | rfl
    · rfl
    · funext k
      fin_cases k <;>
        simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, pairCoeff,
        linkFree, linkMean, hc q.1 p.1, hc q.1 p.2, hc q.2 p.1, hc q.2 p.2] <;>
        ring
  | [p, q, r] =>
    simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> funext k <;> fin_cases k <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, pairCoeff,
        linkFree, linkMean, circle, chain,
        hc q.1 p.1, hc q.1 p.2, hc q.2 p.1, hc q.2 p.2, hc r.1 p.1, hc r.1 p.2, hc r.2 p.1,
        hc r.2 p.2, hc r.1 q.1, hc r.1 q.2, hc r.2 q.1, hc r.2 q.2] <;> ring
  | _ :: _ :: _ :: _ :: _ => exact absurd hP (by
    simp only [List.length_cons]; omega)

theorem pairCoeff_normal (hc : ∀ i j, c i j = c j i) {P : List (Fin 9 × Fin 9)}
    (hP : P.length ≤ 3) : pairCoeff c m (normal P) = pairCoeff c m P :=
  (pairCoeff_perm hc (by simpa using hP) (sortPairs_perm _)).trans
    (pairCoeff_order hc hP)

/-- The coefficients are even in the means. -/
theorem pairCoeff_signs {S : Fin 9 → Fin 9} {u : ℝ} (hu : u * u = 1)
    (hc : ∀ i j : Fin 9, i < 6 → j < 6 → c' i j = c (S i) (S j))
    (hm : ∀ i : Fin 9, i < 6 → m' i = u * m (S i)) {P : List (Fin 9 × Fin 9)} (hP : P.length ≤ 3)
    (h6 : ∀ p ∈ P, p.1 < 6 ∧ p.2 < 6) :
    pairCoeff c' m' P = pairCoeff c m (P.map (Prod.map S S)) := by
  have hu' : u = 1 ∨ u = -1 := mul_self_eq_one_iff.mp hu
  match P with
  | [] => rfl
  | [p] =>
    obtain ⟨p1, p2⟩ := h6 p (by simp)
    rcases hu' with rfl | rfl <;> funext k <;> fin_cases k <;>
      simp [pairCoeff, hc, hm, p1, p2]
  | [p, q] =>
    obtain ⟨p1, p2⟩ := h6 p (by simp)
    obtain ⟨q1, q2⟩ := h6 q (by simp)
    rcases hu' with rfl | rfl <;> funext k <;> fin_cases k <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, pairCoeff,
        linkFree, linkMean, hc, hm, p1, p2, q1, q2]
  | [p, q, r] =>
    obtain ⟨p1, p2⟩ := h6 p (by simp)
    obtain ⟨q1, q2⟩ := h6 q (by simp)
    obtain ⟨r1, r2⟩ := h6 r (by simp)
    rcases hu' with rfl | rfl <;> funext k <;> fin_cases k <;>
      (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, pairCoeff,
        linkFree, linkMean, circle, chain, hc, hm, p1, p2, q1, q2, r1, r2]; try ring)
  | _ :: _ :: _ :: _ :: _ => exact absurd hP (by
    simp only [List.length_cons]; omega)

end Coefficients

/-- **Every move gives the same density.** -/
theorem moveStatement : MoveStatement := by
  intro w hw g
  have hl := move_mem w hw g
  have h := move_relines hw g
  refine ⟨hl, fun t α ht hα => ?_, fun t α ht hα k => ?_⟩
  · have hA := (posDef_word w ht hα).isUnit.map Matrix.detMonoidHom
    rw [wordRate, lineParam_move, h.rad_eq hA, wordRate]
  · have hA : IsUnit (gMat (lineRow w) (lineParam t α)).det :=
      (posDef_word w ht hα).isUnit.map Matrix.detMonoidHom
    have hsum : ∑ i, (α ∘ g.line w) i = ∑ i, α i := Equiv.sum_comp (g.line w) α
    simp only [wordCoeff]
    rw [lineParam_move, h.gU_sq, hsum]
    congr 1
    set c := cov (lineRow w) (lineParam t α)
    set m := mean (lineRow w) (lineExt w) (lineParam t α)
    have hc (i j) : c i j = c j i := cov_symm _ i j
    have hs (i : Fin 9) (hi : i < 6) : g.sign w i = g.side := by
      have : (i : ℕ) < 6 := hi
      simp only [Move.sign, this, ite_true]
    have hu : ((g.side : ℤ) : ℝ) * g.side = 1 := by
      have := h.sq 0
      rwa [hs 0 (by decide)] at this
    have e1 (r) (hr : r ∈ traceTable (g.word w)) :
        pairCoeff (cov (lineRow (g.word w)) (lineParam t α ∘ lineOf (g.line w) g.photon))
          (mean (lineRow (g.word w)) (lineExt (g.word w))
            (lineParam t α ∘ lineOf (g.line w) g.photon)) r.2 =
        pairCoeff c m (normal (r.2.map (Prod.map (lineOf (g.line w) g.photon)
          (lineOf (g.line w) g.photon)))) := by
      obtain ⟨-, h3⟩ := traceTable_spec _ hl
      obtain ⟨h3, -, h6⟩ := h3 r hr
      rw [pairCoeff_normal hc (by simpa using h3)]
      refine pairCoeff_signs hu (fun i j hi hj => ?_) (fun i hi => ?_) h3 h6
      · rw [h.cov_eq, hs i hi, hs j hj, hu, one_mul]
      · rw [h.mean_eq hA, hs i hi]
    have e2 (r) (hr : r ∈ traceTable w) : pairCoeff c m r.2 = pairCoeff c m (normal r.2) :=
      (pairCoeff_normal hc ((traceTable_spec w hw).2 r hr).1).symm
    have key := ((move_table hw g).map fun r => (r.1 : ℝ) * pairCoeff c m r.2 k).sum_eq
    rw [List.map_map, List.map_map] at key
    rw [tableSum, tableSum]
    refine (congrArg List.sum (List.map_congr_left fun r hr => ?_)).trans
      (key.trans (congrArg List.sum (List.map_congr_left fun r hr => ?_)))
    · rw [e1 r hr]; rfl
    · rw [e2 r hr]; rfl

/-! ### Consequences for the densities -/

section Same

variable {w l : List (Letter 2)} {σ : Equiv.Perm (Fin 6)} {τ : Equiv.Perm (Fin 2)}
  (h : SameWord w l σ τ) {t : Fin 2 → ℝ} {α : Fin 6 → ℝ} (ht : ∀ i, 0 < t i) (hα : α ∈ posT 6)

include h ht hα

theorem SameWord.density (κ : ℝ) :
    wordDensity l (t ∘ τ) κ (α ∘ σ) = wordDensity w t κ α := by
  rw [wordDensity_curve, wordDensity_curve, h.rate t α ht hα, funext (h.coeff t α ht hα)]

theorem SameWord.slope : wordSlope l (t ∘ τ) (α ∘ σ) = wordSlope w t α := by
  rw [wordSlope, wordSlope, h.rate t α ht hα, funext (h.coeff t α ht hα)]

theorem SameWord.rest (z : ℝ) : wordRest l (t ∘ τ) z (α ∘ σ) = wordRest w t z α := by
  rw [wordRest, wordRest, h.rate t α ht hα, funext (h.coeff t α ht hα)]

end Same

/-- **Every word has the density of one of the 8 words**, given by their codes. -/
theorem word_class : ∀ l ∈ loopWords 2 0, ∃ c ∈ loopWords 2 0,
    wordCode c ∈ [[0, 1, 1, 2, 2], [0, 1, 2, 1, 2], [0, 1, 2, 2, 1], [1, 0, 1, 2, 2],
      [1, 0, 2, 1, 2], [1, 1, 0, 2, 2], [1, 2, 0, 1, 2], [1, 2, 0, 2, 1]] ∧
    ∃ (π : Equiv.Perm (Fin 2)) (ρ : Equiv.Perm (Fin 6)), ∀ (t : Fin 2 → ℝ) (α : Fin 6 → ℝ),
      (∀ i, 0 < t i) → (∀ i, 0 < α i) → ∀ κ : ℝ,
        wordDensity l t κ α = wordDensity c (t ∘ π) κ (α ∘ ρ) := by
  intro l hl
  obtain ⟨c, hc, g, rfl⟩ := classStatement.2 l hl
  have hc' := classStatement.1 c hc
  have code : ∀ c ∈ classWords, wordCode c ∈ [[0, 1, 1, 2, 2], [0, 1, 2, 1, 2], [0, 1, 2, 2, 1],
      [1, 0, 1, 2, 2], [1, 0, 2, 1, 2], [1, 1, 0, 2, 2], [1, 2, 0, 1, 2], [1, 2, 0, 2, 1]] := by
    decide +kernel
  refine ⟨c, hc', code c hc, g.photon.symm, (g.line c).symm, fun t α ht hα κ => ?_⟩
  have := (moveStatement c hc' g).2.density (t := t ∘ g.photon.symm) (α := α ∘ (g.line c).symm)
    (fun i => ht _) (fun i => hα _) κ
  rw [← this]
  congr 1 <;> funext i <;> simp

/-! ### Transfer -/

section Transfer

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 2))

theorem relabel_symm (p : (ℝ × ℝ) × (Fin n → ℝ)) :
    relabel σ τ (relabel σ.symm τ.symm p) = p := by
  have h (x : Fin 2 → ℝ) (j : Fin 2) : ![x (τ.symm 0), x (τ.symm 1)] (τ j) = x j := by
    have e : ![x (τ.symm 0), x (τ.symm 1)] = x ∘ τ.symm := by
      funext i
      fin_cases i <;> rfl
    rw [e, Function.comp_apply, τ.symm_apply_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
  · exact h ![p.1.1, p.1.2] 0
  · exact h ![p.1.1, p.1.2] 1
  · exact congrArg p.2 (σ.symm_apply_apply i)

theorem relabel_mem {p : (ℝ × ℝ) × (Fin n → ℝ)} (hp : p ∈ allParams n) :
    relabel σ τ p ∈ allParams n := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have h (j : Fin 2) : 0 < ![p.1.1, p.1.2] j := by
    fin_cases j
    · exact h1
    · exact h2
  exact ⟨⟨h _, h _⟩, fun i => h3 (σ i)⟩

theorem relabel_measure : MeasurePreserving (relabel σ τ) (volume.restrict (allParams n))
    (volume.restrict (allParams n)) := by
  have h1 : MeasurePreserving (fun x : ℝ × ℝ => (![x.1, x.2] (τ 0), ![x.1, x.2] (τ 1))) := by
    have ht : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
    rcases ht τ with rfl | rfl
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_swap
  have h2 : MeasurePreserving (fun x : Fin n → ℝ => x ∘ σ) := by
    have := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    convert this using 1
    funext x i
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) σ.symm x (σ i)
    rw [σ.symm_apply_apply] at this
    exact this.symm
  have h3 : MeasurePreserving (relabel σ τ) := h1.prod h2
  have h4 : relabel σ τ ⁻¹' allParams n = allParams n := by
    ext p
    refine ⟨fun hp => ?_, relabel_mem σ τ⟩
    have := relabel_mem σ.symm τ.symm hp
    rwa [show relabel σ.symm τ.symm (relabel σ τ p) = p from relabel_symm σ.symm τ.symm p] at this
  have hm : MeasurableSet (allParams n) :=
    (measurableSet_Ioi.prod measurableSet_Ioi).prod (measurableSet_posT n)
  have := h3.restrict_preimage hm
  rwa [h4] at this

/-- **Integrals and majorants are carried from one word to the other.** -/
theorem transferStatement : TransferStatement := by
  intro n σ τ
  have h := relabel_measure σ τ
  have h' := relabel_measure σ.symm τ.symm
  have hm : MeasurableSet (allParams n) :=
    (measurableSet_Ioi.prod measurableSet_Ioi).prod (measurableSet_posT n)
  let e : ((ℝ × ℝ) × (Fin n → ℝ)) ≃ᵐ ((ℝ × ℝ) × (Fin n → ℝ)) :=
    { toFun := relabel σ τ
      invFun := relabel σ.symm τ.symm
      left_inv := relabel_symm σ.symm τ.symm
      right_inv := relabel_symm σ τ
      measurable_toFun := h.measurable
      measurable_invFun := h'.measurable }
  have he : MeasurableEmbedding (relabel σ τ) := e.measurableEmbedding
  have he' : MeasurableEmbedding (relabel σ.symm τ.symm) := e.symm.measurableEmbedding
  refine ⟨h, fun F F' hF => ⟨fun s hs => ⟨?_, ?_⟩, fun G C r hG hb => ⟨?_, ?_, ?_⟩⟩⟩
  · rw [IntegrableOn, ← h.integrable_comp_emb he]
    exact integrableOn_congr_fun (fun p hp => hF s hs p hp) hm
  · rw [← h.integral_comp he]
    exact setIntegral_congr_fun hm fun p hp => hF s hs p hp
  · exact (h'.integrable_comp_emb he').mpr hG
  · exact h'.integral_comp he' G
  · filter_upwards [h'.quasiMeasurePreserving.ae hb, ae_restrict_mem hm] with p hp hpm s hs
    have := hF s hs _ (relabel_mem σ.symm τ.symm hpm)
    rw [relabel_symm] at this
    rw [this]
    exact hp s hs

end Transfer

end

end QED.FourLoop.QuenchedLoop.Electron
end
