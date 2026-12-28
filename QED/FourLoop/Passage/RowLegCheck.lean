/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegFar
import Mathlib.Tactic.Linarith

/-!
# The checks of a block as one program

`Block.finCheck` and `Block.farCheck` contain all conditions on the numbers of a block: the
exponents, the numbers of the orders, and the test of the leg. If they are true, the row of the
block has a small residual (`Block.finCheck_sound`, `Block.farCheck_sound`).
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

noncomputable section

/-- The value of `p` is true for all entries. -/
def ITree.all {α : Type} (p : α → Bool) (t : ITree α) : Bool :=
  ITree.rec p (fun _ _ _ a b => and a b) t

theorem ITree.all_sound {α : Type} {p : α → Bool} (i : ℕ) :
    ∀ {t : ITree α}, t.all p = true → p (t.get i) = true
  | .leaf _, h => h
  | .node m l r, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    have h3 : (ITree.node m l r).get i = Bool.rec (r.get i) (l.get i) (Nat.blt i m) := rfl
    rw [h3]
    cases Nat.blt i m
    exacts [all_sound i h2, all_sound i h1]

/-- All rows in the entries have numbers below `N`. -/
def entBelow (N : ℕ) (S : List Col) : Bool := List.rec true (fun c _ ih =>
  and (List.rec true (fun p _ ih => and (Nat.blt p.1 N) ih) c.ent) ih) S

theorem entBelow_sound {N : ℕ} {S : List Col} (h : entBelow N S = true) :
    ∀ c ∈ S, ∀ p ∈ c.ent, p.1 < N := by
  induction S with
  | nil => simp
  | cons c S ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    refine List.forall_mem_cons.2 ⟨?_, ih h2⟩
    clear h h2
    generalize c.ent = l at h1 ⊢
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h1
      exact List.forall_mem_cons.2 ⟨Nat.blt_eq.mp h1, ih h2⟩

/-- The conditions on a block that are the same on all legs. The list `os` contains the highest
orders of the functions. -/
def Block.head (B : Block) (N : ℕ) (os : List ℕ) (S : List Col) : Bool :=
  and (and (decide (2 * B.L.s = B.L.h * (B.s - 2 * B.a)))
    (and (Nat.blt 0 B.L.h) (and (Nat.blt 0 B.L.R) (Nat.blt 0 B.L.Q))))
    (and (allBelow (fun i => Nat.beq (B.L.U.get i).o (Nat.succ (at' 0 os i))) N)
      (and (Nat.ble N S.length) (entBelow N S)))

/-- The conditions on the powers, with `A` as in `Block.FarPow`. -/
def Block.pow (B : Block) (A : ℕ) : Bool := allBelow (fun t =>
  and (Nat.ble 1 (Nat.add (B.L.κ t) A))
    (and (Nat.ble (Nat.add (Nat.mul 2 B.a) 2) (Nat.add B.s (Nat.mul 2 (Nat.add (B.L.κ t) A))))
      (or (Nat.beq t 0) (Nat.blt (Nat.add (Nat.mul 2 B.a) 2)
        (Nat.add B.s (Nat.mul 2 (Nat.add (B.L.κ t) A))))))) B.L.es.length

/-- **All checks of a block at finite `x`.** -/
def Block.finCheck (B : Block) (N : ℕ) (os : List ℕ) (S : List Col) (m₁ m₂ : ℕ) : Bool :=
  and (and (B.head N os S) (and (B.pow 0)
    (B.L.U.all fun r => and (Nat.beq r.a 0) (Nat.beq r.q (Nat.succ B.L.D)))))
    (finTest S B.L m₁ m₂)

/-- **All checks of a block on the last leg.** -/
def Block.farCheck (B : Block) (A N : ℕ) (os : List ℕ) (S : List Col) (m₁ m₂ : ℕ) : Bool :=
  and (and (B.head N os S) (and (B.pow A) (B.L.U.all fun r => Nat.ble r.q (Nat.add B.L.D r.a))))
    (farTest S B.L m₁ m₂)

variable {N : ℕ} {o : Fin N → ℕ} {os : List ℕ} {S : List Col} {B : Block} {m₁ m₂ : ℕ}

theorem Block.head_sound (h : B.head N os S = true) (ho : ∀ i : Fin N, os.getD i 0 = o i) :
    2 * B.L.s = B.L.h * (B.s - 2 * B.a) ∧ 0 < B.L.h ∧ 0 < B.L.R ∧ 0 < B.L.Q ∧
      (∀ i : Fin N, (B.L.U.get i).o = o i + 1) ∧ N ≤ S.length ∧
        ∀ j : Fin N, ∀ p ∈ (S.getD j default).ent, p.1 < N := by
  simp only [Block.head, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  have h8 := Nat.le_of_ble_eq_true h6
  refine ⟨of_decide_eq_true h1, Nat.blt_eq.mp h2, Nat.blt_eq.mp h3, Nat.blt_eq.mp h4, fun i => ?_,
    h8, fun j => entBelow_sound h7 _ (getD_mem _ _ (j.2.trans_le h8))⟩
  have h9 := Nat.eq_of_beq_eq_true (allBelow_sound h5 i i.2)
  rw [at'_eq, ho] at h9
  exact h9

theorem Block.pow_sound {A : ℕ} (h : B.pow A = true) : B.FarPow A := by
  unfold Block.pow at h
  have h1 := allBelow_sound h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
  exact ⟨fun t ht => Nat.le_of_ble_eq_true (h1 t ht).1,
    fun t ht => Nat.le_of_ble_eq_true (h1 t ht).2.1,
    fun t ht => (h1 t ht).2.2.imp Nat.eq_of_beq_eq_true Nat.blt_eq.mp⟩

/-- **The soundness of the checks at finite `x`.** -/
theorem Block.finCheck_sound (h : B.finCheck N os S m₁ m₂ = true) (hS : sumTest S m₁ m₂ = true)
    (ho : ∀ i : Fin N, os.getD i 0 = o i) : B.FinOk S o ∧ B.FinPow := by
  simp only [Block.finCheck, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := B.head_sound h1 ho
  have h5 := B.pow_sound h2
  refine ⟨⟨a1, a2, a3, a4, fun i => ?_, a5, a6, a7, m₁, m₂, hS, h4⟩, h5.one_le, h5.pole, h5.log⟩
  have h8 := ITree.all_sound i h3
  rw [Bool.and_eq_true] at h8
  obtain ⟨h6, h7⟩ := h8
  exact ⟨Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7⟩

/-- **The soundness of the checks on the last leg.** -/
theorem Block.farCheck_sound {A : ℕ} (h : B.farCheck A N os S m₁ m₂ = true)
    (hS : sumTest S m₁ m₂ = true) (ho : ∀ i : Fin N, os.getD i 0 = o i) :
    B.FarOk S o ∧ B.FarPow A := by
  simp only [Block.farCheck, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := B.head_sound h1 ho
  exact ⟨⟨a1, a2, a3, a4, fun i => Nat.le_of_ble_eq_true (ITree.all_sound i h3), a5, a6, a7, m₁, m₂,
    hS, h4⟩, B.pow_sound h2⟩

/-- The exponents `as` in the bounds of the functions are not larger than those of the block. -/
def Block.expCheck (B : Block) (A N : ℕ) (os : List ℕ) (as : List ℤ) : Bool := allBelow (fun j =>
  allBelow (fun b => decide (at' 0 as j + A ≤ (B.L.U.get j).a + at' 0 (B.L.U.get j).k b))
    (Nat.succ (at' 0 os j))) N

theorem Block.expCheck_sound {A : ℕ} {as : List ℤ} (h : B.expCheck A N os as = true)
    (ho : ∀ i : Fin N, os.getD i 0 = o i) (s : Ord o) : as.getD s.1 0 ≤ B.expo A s := by
  have h1 := allBelow_sound h s.1 s.1.2
  rw [at'_eq 0 os, ho] at h1
  have h2 := of_decide_eq_true (allBelow_sound h1 s.2 s.2.2)
  rw [at'_eq, at'_eq] at h2
  rw [Block.expo, Block.k]
  linarith

end

end QED.FourLoop.Passage.Leg
