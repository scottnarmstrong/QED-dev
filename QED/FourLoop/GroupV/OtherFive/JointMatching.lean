/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointFunctions
public import QED.FourLoop.Passage.PathRowsJoint

/-!
# The readout at zero and a joint with no lower order residuals

The shell entries occupy distinct places. This reduces the weight
tests to one comparison per place. At one, if the only residual is
in the highest order, the existing function bounds suffice.
-/

open Finset Polynomial QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- At a shell place there is just one coefficient to read. -/
theorem weight_at (c : ℕ → ℚ) (j : Fin 283) :
    ∑ k ∈ range 283 with shellSlot k = shellSlot j, c k = c j := by
  refine sum_eq_single_of_mem j.val (mem_filter.2 ⟨mem_range.2 j.isLt, rfl⟩) ?_
  intro k hk hne
  obtain ⟨hr, he⟩ := mem_filter.1 hk
  have h : (⟨k, mem_range.1 hr⟩ : Fin 283) = j := shellSlot_injective he
  exact (hne (congrArg Fin.val h)).elim

/-- Off the readout there are no coefficients to match. -/
theorem weight_off (c : ℕ → ℚ) (i : Fin 857) (h : ∀ j : Fin 283, shellSlot j ≠ i) :
    ∑ k ∈ range 283 with shellSlot k = i, c k = 0 := by
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨hr, he⟩ := mem_filter.1 hk
  exact (h ⟨k, mem_range.1 hr⟩ he).elim

/-- Testing the 283 entries and the remaining zero weights suffices. -/
theorem match_weights {w η : Fin 857 → ℚ} {c : ℕ → ℚ}
    (on : ∀ j : Fin 283, |w (shellSlot j) - c j| ≤ η (shellSlot j))
    (off : ∀ i : Fin 857, (∀ j : Fin 283, shellSlot j ≠ i) → |w i| ≤ η i) (i : Fin 857) :
    |w i - ∑ k ∈ range 283 with shellSlot k = i, c k| ≤ η i := by
  by_cases h : ∃ j : Fin 283, shellSlot j = i
  · obtain ⟨j, rfl⟩ := h
    rw [weight_at c j]
    exact on j
  · rw [weight_off c i (not_exists.mp h), sub_zero]
    exact off i (not_exists.mp h)

variable {n : ℕ} {r r' : RowFunctions (n := n)} {l : ℕ}
  {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]} {B : Fin n → ℚ} {δ : ℚ}

/-- A common case of the polynomial identity at the joint.
The order `K` itself is left free. -/
structure ValueJoint (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X])
    (r r' : RowFunctions (n := n)) (l : ℕ) (B : Fin n → ℚ) (δ : ℚ) where
  K : ℕ
  left : SingularTermsAtOne r l K
  right : SingularTermsAtOne r' 0 K
  y : Fin n → ℚ[X]
  d : Fin n → ℚ
  w : Fin n → ℚ[X]
  eq : ∀ i, ∑ j : Fin r.N, left.finitePart j * r.S j i - ∑ j : Fin r'.N,
      right.finitePart j * r'.S j i =
    (X - 1) * (derivative (y i * (e i).map (Int.castRingHom ℚ)) +
      ∑ j, y j * (m j i).map (Int.castRingHom ℚ)) -
      (K : ℚ[X]) * (y i * (e i).map (Int.castRingHom ℚ)) +
      (C (d i) * (X - 1) ^ K + (X - 1) ^ (K + 1) * w i)
  err : ∑ i, |d i| * B i ≤ δ

/-- No derivative bound is required if the lower order residuals vanish. -/
noncomputable def ValueJoint.data (J : ValueJoint e m r r' l B δ) {G : ℝ → Fin n → ℝ}
    (bound : ∀ i, |G 1 i| ≤ B i) : JointAtOneData e m r r' l G δ where
  K := J.K
  left := J.left
  right := J.right
  y := J.y
  d i k := if k = J.K then J.d i else 0
  w := J.w
  eq i := by
    rw [sum_eq_single_of_mem J.K (mem_range.2 (Nat.lt_succ_self J.K))
      (fun k _ h => by rw [ite_eq_right h, map_zero, zero_mul]), ite_eq_left rfl]
    exact J.eq i
  β i _ := B i
  bound i k _ h := by
    by_cases hk : k = J.K
    · rw [hk, Nat.sub_self, tcoef_zero]
      exact bound i
    · exact (h (ite_eq_right hk)).elim
  err := by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) J.err
    rw [sum_eq_single_of_mem J.K (mem_range.2 (Nat.lt_succ_self J.K))
      (fun k _ h => by rw [ite_eq_right h, abs_zero, zero_mul]), ite_eq_left rfl]

end QED.FourLoop.GroupV.OtherFive
