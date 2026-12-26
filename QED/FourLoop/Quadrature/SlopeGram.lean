/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopePositive
public import QED.ChainProof.SetDWardParamSchur
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial positivity from comparison of all ordered minors
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open QED.ChainProof.SetDWard QED.Integration.LoopParam Matrix
namespace QFT.Slopes
noncomputable section

variable {n : ℕ}

variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
variable {w : Point n → ι → ℝ}

theorem gram_pos (hw : ∀ i, Positive 1 (fun x => w x i)) (A : Matrix ι J ℝ) :
    Positive (Fintype.card J) (fun x => (sdWeightedGram (w x) A A).det) := by
  apply Positive.unscale (c:=((Fintype.card J).factorial:ℝ)) (by positivity)
  simp only [sd_factorial_det_weightedGram,mul_assoc,←pow_two]
  apply Positive.sum
  intro f _
  have hp := Positive.prod Finset.univ (fun j _ => hw (f j))
  rw [Finset.card_univ] at hp
  exact hp.right (sq_nonneg _)

theorem gram_gap (hw : ∀ i, Positive 1 (fun x => w x i)) (A B : Matrix ι J ℝ)
    (h : ∀ f : J → ι, (B.submatrix f id).det ^ 2 ≤ (A.submatrix f id).det ^ 2) :
    Positive (Fintype.card J) (fun x =>
      (sdWeightedGram (w x) A A).det - (sdWeightedGram (w x) B B).det) := by
  apply Positive.unscale (c:=((Fintype.card J).factorial:ℝ)) (by positivity)
  simp only [mul_sub,sd_factorial_det_weightedGram,←Finset.sum_sub_distrib,mul_assoc,←pow_two]
  apply Positive.sum
  intro f _
  have hp := Positive.prod Finset.univ (fun j _ => hw (f j))
  rw [Finset.card_univ] at hp
  exact (hp.right (sub_nonneg.mpr (h f))).congr fun _ _ => mul_sub _ _ _

variable {L : ℕ}
abbrev Rows (n L : ℕ) := Fin (n+1) → Fin L → ℝ

def u (a : Rows n L) (x : Point n) := symanzikU a (simplexPoint x)

theorem u_pos (a : Rows n L) : Positive L (u a) := by
  have hp := gram_pos (w:=simplexPoint) Positive.coord (Matrix.of a)
  rw [Fintype.card_fin] at hp
  refine hp.congr ?_
  intro x _
  rw [u,symanzikU]
  apply congrArg Matrix.det
  ext j k
  simp only [sdWeightedGram,Matrix.of_apply,symanzikMatrix]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end QFT.Slopes
end
