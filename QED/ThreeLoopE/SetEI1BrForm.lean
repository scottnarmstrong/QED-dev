/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordRename
public import QED.ThreeLoopE.SetEI1Group
public import QED.ThreeLoopE.SetEI1H8Roots

/-!
# A term with a pair outside the table, as one formal sum

In a term with words `[d, x, l]` whose pair `(d, l)` is not in the table (`RatSys.term_value`) some
kernels cancel only in the sum over the words, so the value is compared with its rows as a whole.
This file has the operations on formal sums for this comparison (`i1Neg`, `i1Dot`), and for the
glued words of a `RatSys`: products are shuffles (`RatSys.mult`), and further roots do not change
them (`RatSys.glues_more`).
-/

@[expose] public section

open Set Filter QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

section Formal

variable {Λ : ℕ → ℝ} {Y : List ℕ → ℝ} {β : Type*}

/-- The negative of a sum. -/
def i1Neg (S : MwordSum) : MwordSum := S.map fun p => (p.1, p.2.map (-1 * ·))

/-- The sum of the products `K w * E w`; the factors are evaluated first. -/
def i1Dot (W : List β) (K E : β → MwordSum) : MwordSum :=
  W.flatMap fun w => forceSum (K w) fun A => forceSum (E w) fun B => mul A B

/-- The words of the sum have their letters in `J`. -/
def i1Sup (J : List ℕ) (S : MwordSum) : Bool :=
  S.all fun p => (p.1.headD []).all fun j => J.contains j

theorem i1Neg_value (S : MwordSum) : value 0 Λ Y (i1Neg S) = -value 0 Λ Y S := by
  induction S with
  | nil => exact neg_zero.symm
  | cons p S ih =>
    have h (c : List ℤ) : poly 0 (c.map (-1 * ·)) = -poly 0 c := by cases c <;> simp [poly]
    rw [i1Neg, List.map_cons, value_cons, ← i1Neg, ih, value_cons, h]; ring

theorem i1Flat_value (W : List β) (E : β → MwordSum) :
    value 0 Λ Y (W.flatMap E) = (W.map fun w => value 0 Λ Y (E w)).sum := by
  induction W with
  | nil => simp
  | cons w W ih => rw [List.flatMap_cons, value_append, ih, List.map_cons, List.sum_cons]

theorem i1Dot_value (hY : Mult Y) (W : List β) (K E : β → MwordSum) : value 0 Λ Y (i1Dot W K E) =
    (W.map fun w => value 0 Λ Y (K w) * value 0 Λ Y (E w)).sum := by
  rw [i1Dot, i1Flat_value]
  exact congrArg List.sum (List.map_congr_left fun w _ => by
    rw [forceSum_eq, forceSum_eq, mul_value _ _ hY])

end Formal

namespace RatSys

variable {T : MwordTable} {r : ℕ → RatLetter} {R Λ : ℕ → ℝ} {d : ℕ} {b κ : ℝ} {Z : Finset ℝ}

/-- Products of the glued words are shuffles. -/
theorem mult (S : RatSys T r R Λ d b κ Z) {u : ℝ} (hu : 0 < u) (hZ : u ∉ Z) :
    Mult fun v => mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) u :=
  ⟨(S.glue []).1 u, fun v w => S.glue_mul v w u hu hZ⟩

/-- The glued words do not change with further roots `L`. -/
theorem glues_more (S : RatSys T r R Λ d b κ Z) {L : List ℝ} (hL : (0 :: L).Pairwise (· < ·))
    (hs : ∀ z ∈ Z, z ∈ L) {u : ℝ} (hu : 0 < u) (huL : u ∉ L) (v : List ℕ) :
    mwordGlues 0 L (v.map R) u = mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) u := by
  have hmem (z : ℝ) : z ∈ Z.sort (· ≤ ·) ↔ z ∈ Z := Finset.mem_sort _
  have hpw : (0 :: Z.sort (· ≤ ·)).Pairwise (· < ·) := List.pairwise_cons.2
    ⟨fun z hz => S.hZ z ((hmem z).1 hz), ((Finset.pairwise_sort _ _).and
      (Finset.sort_nodup _ _)).imp fun h => lt_of_le_of_ne h.1 h.2⟩
  refine h8_glues_more hpw hL (fun z hz => hs z ((hmem z).1 hz)) (fun c hc => ?_) hu huL
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  rcases i.eq_zero_or_pos with rfl | hi
  · exact .inl S.hR0.ge
  · exact (S.hR i hi).imp le_of_lt fun h => (hmem _).2 h

end RatSys

end QED.ThreeLoopE
