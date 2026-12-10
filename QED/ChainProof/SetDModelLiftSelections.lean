/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelClosedLiftFactors
public import QED.ChainProof.SetDModelLiftedMarginReal

/-!
# Products of closed-denominator choices

Expanding the inserted denominators gives choices indexed by their ordered
row list. Reflection and the covariance bounds use exactly the centered
and shift multiplicities of the lifted sector estimates.
-/

public section

open Complex Matrix
open QED.ChainProof.SetDWard QED.Integration.LoopParam QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

/-- All four-part expansions of an ordered list of closed factors. -/
@[expose] def sdModelLiftSelections : List (Fin 8) → List (List (Fin 8 × Fin 4))
  | [] => [[]]
  | i :: r => (List.finRange 4).flatMap fun s => (sdModelLiftSelections r).map ((i, s) :: ·)

/-- Every selection has the prescribed closed rows in their original order. -/
theorem sdModel_liftSelection_rows {r : List (Fin 8)} {l : List (Fin 8 × Fin 4)}
    (hl : l ∈ sdModelLiftSelections r) : l.map Prod.fst = r := by
  induction r generalizing l with
  | nil => simpa [sdModelLiftSelections] using hl
  | cons i r ih =>
    obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hl
    obtain ⟨l', hh, rfl⟩ := List.mem_map.mp hs
    simp only [List.map_cons, ih hh]

private theorem sum_liftChoices_map (i : Fin 8) (l : List (List (Fin 8 × Fin 4)))
    (s : Fin 4) (F : Fin 8 → Fin 4 → ℂ) :
    ((l.map ((i, s) :: ·)).map fun l' => (l'.map fun j => F j.1 j.2).prod).sum =
      F i s * (l.map fun l' => (l'.map fun j => F j.1 j.2).prod).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, mul_add]

private theorem sum_map_flatMap_liftChoices (i : Fin 8) (l : List (List (Fin 8 × Fin 4)))
    (s : List (Fin 4)) (F : Fin 8 → Fin 4 → ℂ) :
    ((s.flatMap fun k => l.map ((i, k) :: ·)).map fun l' => (l'.map fun j => F j.1 j.2).prod).sum =
      (s.map (F i)).sum * (l.map fun l' => (l'.map fun j => F j.1 j.2).prod).sum := by
  induction s with
  | nil => simp
  | cons k s ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, sum_liftChoices_map,
      ih, List.map_cons, List.sum_cons, add_mul]

/-- Summing all selected products recovers the product of the closed-factor sums. -/
theorem sdModel_sum_liftSelections (r : List (Fin 8)) (F : Fin 8 → Fin 4 → ℂ) :
    ((sdModelLiftSelections r).map fun l => (l.map fun j => F j.1 j.2).prod).sum =
      (r.map fun i => ∑ s, F i s).prod := by
  induction r with
  | nil => simp [sdModelLiftSelections]
  | cons i r ih =>
    simp only [sdModelLiftSelections, List.map_cons, List.prod_cons,
      sum_map_flatMap_liftChoices, ih, ← List.ofFn_eq_map, List.sum_ofFn]

/-- The extra-factor product has the parity of the number of centered factors. -/
theorem sdModel_closedLiftProduct_reflect (o : Bool) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (l : List (Fin 8 × Fin 4)) :
    (l.map fun j => sdModelClosedLiftFactor o z (-ℓ) j.1 j.2).prod =
      (-1 : ℂ) ^ (sdModelLiftCenter l).length *
        (l.map fun j => sdModelClosedLiftFactor o z ℓ j.1 j.2).prod := by
  induction l with
  | nil => simp [sdModelLiftCenter]
  | cons j l ih =>
    obtain ⟨i, s⟩ := j
    rw [List.map_cons, List.prod_cons, ih, sdModel_closedLiftFactor_reflect]
    fin_cases s <;>
      simp [sdModelLiftCenter, List.flatMap_cons, pow_add] <;> ring

/-- The product bound preserves all center and shift multiplicities. -/
theorem sdModel_norm_closedLiftProduct_le (o : Bool) (z : Fin 8 → ℝ)
    (hA : (symanzikMatrix (sdSoftAlpha o) z).PosDef) (ℓ : Fin 3 → Fin 4 → ℝ)
    (l : List (Fin 8 × Fin 4)) :
    ‖(l.map fun j => sdModelClosedLiftFactor o z ℓ j.1 j.2).prod‖ ≤
      4 ^ l.length *
        (((sdModelLiftCenter l).map fun i =>
          sdSoftVarianceRoot o z i *
            Real.sqrt (euclQuad (symanzikMatrix (sdSoftAlpha o) z) ℓ)).prod *
          ((sdModelLiftShift l).map (sdSoftShiftAbs o z)).prod) := by
  let H := fun i =>
    sdSoftVarianceRoot o z i * Real.sqrt (euclQuad (symanzikMatrix (sdSoftAlpha o) z) ℓ)
  let S := sdSoftShiftAbs o z
  change _ ≤ 4 ^ l.length * (((sdModelLiftCenter l).map H).prod *
    ((sdModelLiftShift l).map S).prod)
  have hH (i : Fin 8) : 0 ≤ H i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hS (i : Fin 8) : 0 ≤ S i := by
    change 0 ≤ sdSoftShiftAbs o z i
    rw [sd_softShiftAbs_eq o z hA.det_pos]
    exact abs_nonneg _
  induction l with
  | nil => simp [sdModelLiftCenter, sdModelLiftShift]
  | cons j l ih =>
    obtain ⟨i, s⟩ := j
    simp only [List.map_cons, List.prod_cons, norm_mul]
    have h := sdModel_norm_closedLiftFactor_le o z hA ℓ i s
    have hnon : 0 ≤ 4 * (![1, H i ^ 2, S i ^ 2, H i * S i] : Fin 4 → ℝ) s := by
      fin_cases s <;> simp [hH, hS, mul_nonneg (hH i) (hS i)]
    refine (mul_le_mul h ih (norm_nonneg _) hnon).trans (le_of_eq ?_)
    fin_cases s <;>
      simp [sdModelLiftCenter, sdModelLiftShift, List.flatMap_cons, H, S, pow_succ] <;>
      ring

end QED.ChainProof.SetDModel
