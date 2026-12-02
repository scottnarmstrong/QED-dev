/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamAlgebra
import QED.Integration.LoopWickGrowth

/-! # A trial-energy lower bound for the set (d) Symanzik remainder -/

public section

open Complex Matrix
open QED.Integration.LoopParam
open QED.Integration.Spatial (quadForm)
open QED.Integration.TwoLoop (minkowski_dot_self)

namespace QED.ChainProof.SetDWard

/-- A trial choice of loop energies bounds the negative energy contribution to
the second Symanzik remainder. Spatial squares can be discarded. -/
theorem sd_symanzikV_ge_trialEnergy {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M z : Fin (n + 1) → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1) (hdet : symanzikU a z ≠ 0)
    (t : Fin L → ℝ) :
    (∑ i, z i * (M i ^ 2 - (∑ s, a i s * t s + p i 0) ^ 2)) ≤ symanzikV a p M z := by
  let v := -spatialShift a p z
  let A := symanzikMatrix a z
  let τ := energyShift a p z
  let k := fun i => lineMomentum a p i (loopMomenta t v)
  have he (i : Fin (n + 1)) : k i 0 = ∑ s, a i s * t s + p i 0 := by
    simp [k, lineMomentum, loopMomenta]
  have hq : 0 ≤ (t + τ) ⬝ᵥ A *ᵥ (t + τ) := by
    have hexpand :
        (t + τ) ⬝ᵥ A *ᵥ (t + τ) =
          ∑ i, ∑ x : Fin L, ∑ y : Fin L,
            (t + τ) x * (z i * a i x * a i y * (t + τ) y) := by
      simp only [A, dotProduct, mulVec, symanzikMatrix, of_apply, Finset.mul_sum,
        Finset.sum_mul]
      simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin L))
        (t := Finset.univ (α := Fin (n + 1)))]
    rw [hexpand]
    refine Finset.sum_nonneg fun i _ => ?_
    have hi : (∑ x : Fin L, ∑ y : Fin L,
        (t + τ) x * (z i * a i x * a i y * (t + τ) y)) =
        z i * (∑ x, a i x * (t + τ) x) ^ 2 := by
      rw [pow_two]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hi]
    exact mul_nonneg (hz i) (sq_nonneg _)
  have hs : quadForm A (v + spatialShift a p z) = 0 := by
    simp [v, QED.Integration.Spatial.quadForm_eq_sum]
  have h := congrArg Complex.re (sum_mul_lineDenom_eq a p M 0 hz1 hdet t v)
  have hsimp : (∑ i, z i * (Minkowski.dot (k i) (k i) + M i ^ 2)) =
      -((t + τ) ⬝ᵥ A *ᵥ (t + τ)) + symanzikV a p M z := by
    simpa only [lineDenom, ofReal_zero, zero_mul, sub_zero, re_sum, mul_re, ofReal_re,
      ofReal_im, mul_zero, neg_re, add_re, k, A, τ, hs, zero_add] using h
  calc
    _ ≤ ∑ i, z i * (Minkowski.dot (k i) (k i) + M i ^ 2) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hz i)
      rw [minkowski_dot_self, ← he]
      have hsp : 0 ≤ ∑ c : Fin 3, k i c.succ ^ 2 :=
        Finset.sum_nonneg fun c _ => sq_nonneg _
      linarith
    _ ≤ _ := by linarith

end QED.ChainProof.SetDWard

end
