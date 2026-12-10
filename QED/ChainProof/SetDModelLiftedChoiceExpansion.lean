/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedChoiceBound
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Reflection of the filled word

In the reflection average, the parity counts centered factors from both
the original spin word and all inserted closed denominators.
-/

public section

open Complex
open QED.ChainProof.SetDWard QED.Integration.LoopParam QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

/-- The lifted numerator on the centered contour. -/
@[expose] noncomputable def sdModelLiftedNumerator (w : SdSoftWord) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  (∏ i, (sdSoftWordConst w z i + sdSoftWordLinear w ℓ i)) *
    ((sdModelLiftExtra w.g w.j w.bump).map fun i => ∑ s, sdModelClosedLiftFactor w.o z ℓ i s).prod

private noncomputable def liftedRadialInverse (w : SdSoftWord) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  (((euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ +
    symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) z : ℝ) : ℂ) ^ 14)⁻¹

/-- The reflected lifted kernel at the common denominator power. -/
@[expose] noncomputable def sdModelLiftedEvenKernel (w : SdSoftWord) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  ((sdModelLiftedNumerator w z ℓ + sdModelLiftedNumerator w z (-ℓ)) / 2) *
    (((euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ +
      symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) z : ℝ) : ℂ) ^ 14)⁻¹

private theorem liftedRadialInverse_neg (w : SdSoftWord) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    liftedRadialInverse w z (-ℓ) = liftedRadialInverse w z ℓ := by
  simp only [liftedRadialInverse, euclQuad, Pi.neg_apply, neg_mul_neg]

private theorem choiceKernel_reflect (w : SdSoftWord) (T : Finset (Fin 7))
    (l : List (Fin 8 × Fin 4)) (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelLiftedChoiceKernel w T l z (-ℓ) =
      (-1 : ℂ) ^ (T.card + (sdModelLiftCenter l).length) * sdModelLiftedChoiceKernel w T l z ℓ := by
  simp only [sdModelLiftedChoiceKernel, sdSoftChoiceKernel, sd_softWordLinear_neg,
    Finset.prod_neg, sdModel_closedLiftProduct_reflect, euclQuad, Pi.neg_apply, neg_mul_neg,
    pow_add]
  ring

private theorem numerator_expand (w : SdSoftWord) (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelLiftedNumerator w z ℓ * liftedRadialInverse w z ℓ =
      ∑ T ∈ (Finset.univ : Finset (Fin 7)).powerset,
        ((sdModelLiftSelections (sdModelLiftExtra w.g w.j w.bump)).map
          fun l => sdModelLiftedChoiceKernel w T l z ℓ).sum := by
  simp only [sdModelLiftedNumerator, liftedRadialInverse, sdModelLiftedChoiceKernel,
    sdSoftChoiceKernel, List.sum_map_mul_left, sdModel_sum_liftSelections]
  simp_rw [add_comm (sdSoftWordConst w z _), Finset.prod_add, Finset.sum_mul]
  exact Finset.sum_congr rfl fun T _ => by ring

/-- The full reflected word is the sum of its combined even selections. -/
theorem sdModel_liftedEvenKernel_expand (w : SdSoftWord) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelLiftedEvenKernel w z ℓ =
      ∑ T ∈ (Finset.univ : Finset (Fin 7)).powerset,
        ((sdModelLiftSelections (sdModelLiftExtra w.g w.j w.bump)).map fun l =>
          if (T.card + (sdModelLiftCenter l).length) % 2 = 0 then
            sdModelLiftedChoiceKernel w T l z ℓ else 0).sum := by
  change (sdModelLiftedNumerator w z ℓ + sdModelLiftedNumerator w z (-ℓ)) /
    2 * liftedRadialInverse w z ℓ = _
  rw [div_mul_eq_mul_div, add_mul, ← liftedRadialInverse_neg w z ℓ,
    liftedRadialInverse_neg w z ℓ]
  conv_lhs =>
    enter [1, 2, 2]
    rw [← liftedRadialInverse_neg w z ℓ]
  rw [numerator_expand, numerator_expand, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [← List.sum_map_add, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro l _
  rw [choiceKernel_reflect]
  rcases Nat.even_or_odd (T.card + (sdModelLiftCenter l).length) with h | h
  · rw [h.neg_one_pow, ite_eq_left (Nat.even_iff.mp h)]
    ring
  · rw [h.neg_one_pow, ite_eq_right (by have := Nat.odd_iff.mp h; omega)]
    ring

end QED.ChainProof.SetDModel
