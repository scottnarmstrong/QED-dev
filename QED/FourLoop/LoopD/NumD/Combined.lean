/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedSums
public import QED.FourLoop.LoopD.NumD.Functions
public import QED.FourLoop.LoopD.NumD.SumDecay

/-!
# The functions of the system of group IV(d)

All functions but one are single labels. The function `lim` is a sum of labels.

* `S`: the functions; `sumList` are the labels of the sum with their coefficients;
* `conv_S`, `seeds_S`: the labels converge at `d = 4`, and the reduction accepts the functions;
* `boundB`, `boundPw`, `bound_S`: **the bounds of all labels** at `d = 4` for `x ≥ 1`;
* `decays_S`: **the decay of all functions** for `x → ∞`.
-/

@[expose] public section

noncomputable section

open QED.Algebra.RowCert (Poly Side)
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB
open QED.FourLoop.LoopB.Families (seedsOk convLab_spec)
open QED.FourLoop.Passage.Leg (Stored)

namespace QED.FourLoop.LoopD.NumD

/-- **The functions**: single labels with the coefficient `1`, and one sum of labels. -/
def S (i : Fin N) : Side := if i = lim then sumSide sumList else NumberB.one (label i)

theorem S_lim : S lim = sumSide sumList := ite_eq_left rfl

theorem S_ne {i : Fin N} (h : i ≠ lim) : S i = NumberB.one (label i) := ite_eq_right h

theorem mem_sum {u : ℕ × Poly} (hu : u ∈ S lim) :
    u.1 ∈ sumList.map Prod.fst ∧ ∀ t ∈ u.2, t.1 = 0 := by
  rw [S_lim] at hu
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
  refine ⟨List.mem_map_of_mem hq, fun t ht => ?_⟩
  rw [List.mem_singleton.1 ht]

/-- The labels of the sum are those of the table of bounds. -/
theorem sum_bounds : ∀ κ ∈ sumList.map Prod.fst, κ ∈ sumBounds.map Prod.fst := by
  have h : ((sumList.map Prod.fst).all fun κ => (sumBounds.map Prod.fst).any (Nat.beq κ)) =
      true := by decide +kernel
  intro κ hκ
  obtain ⟨κ', h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 h κ hκ)
  exact Nat.eq_of_beq_eq_true h2 ▸ h1

/-- **All labels converge at `d = 4`.** -/
theorem conv_S (i : Fin N) (u : ℕ × Poly) (hu : u ∈ S i) : Conv u.1 := by
  by_cases h : i = lim
  · subst h
    exact convLab_spec (sum_ok _ (mem_sum hu).1)
  · rw [S_ne h] at hu
    rw [List.mem_singleton.1 hu]
    exact convLab_spec (conv_ok i h)

/-- The reduction accepts the functions. -/
theorem seeds_S (i : Fin N) : seedsOk (S i) = true := by
  by_cases h : i = lim
  · subst h
    rw [S_lim]
    decide +kernel
  · rw [S_ne h]
    exact seeds_ok i h

/-- The bound of a label in the table for the sum. -/
def sumEntry (κ : ℕ) : Option (ℕ × ℕ) := sumBounds.find? fun u => Nat.beq u.1 κ

/-- The constants of the bounds of all labels. -/
def boundB (κ : ℕ) : ℚ := (sumEntry κ).elim (expB κ) fun u => u.2

/-- The powers of the bounds of all labels. -/
def boundPw (κ : ℕ) : ℕ := (sumEntry κ).elim (expPw κ) fun _ => 0

/-- **The bounds of all labels** at `d = 4` for `x ≥ 1`. -/
theorem bound_S (i : Fin N) (u : ℕ × Poly) (hu : u ∈ S i) :
    LabBound u.1 (boundB u.1) (boundPw u.1) := by
  rcases h : sumEntry u.1 with _ | v
  · have hi : i ≠ lim := by
      rintro rfl
      obtain ⟨v, hv, h1⟩ := List.mem_map.1 (sum_bounds _ (mem_sum hu).1)
      refine List.find?_eq_none.1 h v hv ?_
      rw [h1]
      exact Nat.beq_refl _
    rw [boundB, boundPw, h]
    rw [S_ne hi] at hu
    rw [List.mem_singleton.1 hu]
    exact lab_bound i hi
  · have h0 : Nat.beq v.1 u.1 = true :=
      List.find?_some (l := sumBounds) (p := fun v : ℕ × ℕ => Nat.beq v.1 u.1) h
    have h1 : v.1 = u.1 := Nat.eq_of_beq_eq_true h0
    have h2 := labBound_sum v (List.mem_of_find?_eq_some h) (h1 ▸ conv_S i u hu)
    rw [boundB, boundPw, h, ← h1]
    simpa using h2

/-- The decay in the list of `lim` is that of the sum. -/
theorem decay_lim : Stored.decOf decay lim 0 = (3, 4) := by
  decide +kernel

/-- **The decay of all functions** for `x → ∞`. -/
theorem decays_S (i : Fin N) : SideDecays (S i) (Stored.decOf decay i 0) := by
  by_cases h : i = lim
  · subst h
    rw [decay_lim]
    exact sideDecays_sum (conv_S lim) (fun u hu => sum_bounds _ (mem_sum hu).1)
      fun u hu => (mem_sum hu).2
  · rw [S_ne h]
    exact side_decays i h

end QED.FourLoop.LoopD.NumD

end
