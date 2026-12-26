/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeGram
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting a row into two equal weights and flipping its last column
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open QED.ChainProof.SetDWard QED.Integration.LoopParam Matrix
namespace QFT.Slopes
noncomputable section

variable {n L : ℕ}

abbrev copies (n : ℕ) := Fin (n+1) × Bool
abbrev plusOne (L : ℕ) := Fin L ⊕ Fin 1

def split (z : Weights n) (i : copies n) := z i.1 * (1/2)
def same (a : Rows n L) (b : Weights n) : Matrix (copies n) (plusOne L) ℝ :=
  Matrix.of fun i => Sum.elim (a i.1) (fun _ => b i.1)
def signs (a : Rows n L) (b : Weights n) : Matrix (copies n) (plusOne L) ℝ :=
  Matrix.of fun i => Sum.elim (a i.1) (fun _ => if i.2 then b i.1 else -b i.1)

variable (a : Rows n L) (b z : Weights n)

theorem same_gram :
    sdWeightedGram (split z) (same a b) (same a b) =
      sdWeightedGram z (sdAugmentRows a b) (sdAugmentRows a b) := by
  ext i j
  simp only [sdWeightedGram,Matrix.of_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    same,split,sdAugmentRows]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem signs_gram :
    sdWeightedGram (split z) (signs a b) (signs a b) =
      Matrix.fromBlocks (symanzikMatrix a z) 0 0
        (Matrix.of fun _ _ : Fin 1 => ∑ i, z i * b i^2) := by
  ext i j
  cases i <;> cases j <;>
    simp only [sdWeightedGram,Matrix.of_apply,Fintype.sum_prod_type,Fintype.sum_bool,signs,split,
      Sum.elim_inl,Sum.elim_inr,↓reduceIte,Bool.false_eq_true,symanzikMatrix,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_eq_zero fun _ _ => by ring
  · exact Finset.sum_eq_zero fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

def SignTest :=
  ∀ f : plusOne L → copies n, ((same a b).submatrix f id).det^2 ≤
    ((signs a b).submatrix f id).det^2

def shiftForm (x : Point n) := u a x *
  ((∑ i, simplexPoint x i * b i^2) - remainder a (simplexPoint x) b)

theorem shift_positive (hu : ∀ x ∈ inside n, 0 < u a x) (ht : SignTest a b) :
    Positive (L+1) (shiftForm a b) := by
  have hp := gram_gap (w:=fun x => split (simplexPoint x))
    (fun j => (Positive.coord j.1).right (by norm_num : (0:ℝ) ≤ 1/2))
    (signs a b) (same a b) ht
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hp
  refine hp.congr fun x hx => ?_
  rw [signs_gram,same_gram,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_one,
    Matrix.of_apply,sd_augmentedGram_det _ _ _ (hu x hx).ne',shiftForm,u,symanzikU]
  ring

end
end QFT.Slopes
end
