/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.HeightMinor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A floor from the loop count and physical mass scales
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open QED.ChainProof.SetDWard QED.Integration.LoopParam Matrix
namespace QFT.Slopes
noncomputable section

variable {n L : ℕ}

variable {a : Rows n L} {b M : Weights n} {p : External n} {m t : ℝ}

theorem copies_integral (ha : IntegralRows (Matrix.of a)) (hb : ∀ i, ∃ z : ℤ, b i = z) :
    IntegralRows (signs a b) ∧ IntegralRows (same a b) := by
  constructor <;> intro i j <;> rcases j with j|j
  · exact ha i.1 j
  · obtain ⟨z,hz⟩ := hb i.1
    simp only [signs,Matrix.of_apply,Sum.elim_inr,hz]
    split
    · exact ⟨z,rfl⟩
    · exact ⟨-z,(Int.cast_neg _).symm⟩
  · exact ha i.1 j
  · exact hb i.1

theorem shift_floor (ha : IntegralRows (Matrix.of a)) (hb : ∀ i, ∃ z : ℤ, b i = z)
    (hu : ∀ x ∈ inside n, 0 < u a x) (ht : SignTest a b) :
    Floor (L+1) (baseShift L) (shiftForm a b) := by
  obtain ⟨h₁,h₂⟩ := copies_integral ha hb
  have hw (i : copies n) : Floor 1 (1/2) (fun x => split (simplexPoint x) i) := by
    simpa only [Nat.add_zero,one_mul,split] using
      (Floor.coord i.1).mul (Floor.const (by norm_num : (0:ℝ)<1/2))
  have hp := gap_floor (w:=fun x => split (simplexPoint x)) hw (by norm_num) h₁ h₂ ht
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hp
  refine hp.congr fun x hx => ?_
  rw [signs_gram,same_gram,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_one,
    Matrix.of_apply,sd_augmentedGram_det _ _ _ (hu x hx).ne',shiftForm,u,symanzikU]
  ring

def baseF (L : ℕ) (m t : ℝ) := min (baseU L * t) (baseShift L * m^2)
def level (L d r : ℕ) (m t : ℝ) := (baseU L)^(d+2) * (baseF L m t)^r

theorem second_floor (ha : IntegralRows (Matrix.of a)) (hb : ∀ i, ∃ z : ℤ, b i = z)
    (hu : ∀ x ∈ inside n, 0 < u a x) (hs : SignTest a b) (hm : 0 < m)
    (ht : 0 < t) (hM : ∀ i, M i^2 - m^2*b i^2 = 0 ∨ t ≤ M i^2 - m^2*b i^2)
    (hv : ∀ x ∈ inside n, v a p M x = (∑ i, simplexPoint x i * M i^2)
        - m^2 * remainder a (simplexPoint x) b) :
    Floor (L+1) (baseF L m t) (second a p M) := by
  have hw (i) : Floor 0 t (fun _ : Point n => M i^2 - m^2*b i^2) := by
    rcases hM i with h|h
    · rw [h];exact Floor.zero _ _ ht
    · exact (Floor.const (ht.trans_le h)).restrict ht h
  have hp : Floor 1 t (fun x => ∑ i, simplexPoint x i * (M i^2 - m^2*b i^2)) :=
    Floor.sum _ ht (fun i _ => by
      simpa only [Nat.add_zero,one_mul] using (Floor.coord i).mul (hw i))
  have h₁ := (u_floor _ ha).mul hp
  have h₂ := (shift_floor ha hb hu hs).mul (Floor.const (pow_pos hm 2))
  have h₀ := lt_min h₁.pos h₂.pos
  have h := (h₁.restrict h₀ (min_le_left _ _)).add (h₂.restrict h₀ (min_le_right _ _))
  refine h.congr fun x hx => ?_
  rw [second,hv x hx,shiftForm]
  have hh : (∑ i, simplexPoint x i * (m^2 * b i^2)) = m^2 * ∑ i, simplexPoint x i * b i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_sub,Finset.sum_sub_distrib,hh]
  ring

theorem den_floor (d r : ℕ) (ha : IntegralRows (Matrix.of a))
    (h : Floor (L+1) (baseF L m t) (second a p M)) :
    Floor ((d+r)*L+(2*L+r)) (level L d r m t) (den a p M d r) := by
  rw [show (d+r)*L+(2*L+r) = (d+2)*L+r*(L+1) by ring]
  exact ((u_floor _ ha).pow _).mul (h.pow _)

end
end QFT.Slopes
end
