/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Relabel
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# The shapes as a finite search

The search follows the photon line: from a field `s` on the open line it goes to the contracted
field `x`, looks for the other end `y` of the element of `x`, and goes on from there.
-/

@[expose] public section

open QED.WickModel

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {g : Graded.Grading κ}

/-- Deciding a statement about the partner of a field needs no search. -/
instance decidablePartner {α β : Type*} (e : α ⊕ β) (P : β → Prop) [DecidablePred P] :
    Decidable (∃ x, e = .inr x ∧ P x) :=
  match e with
  | .inl _ => isFalse (by rintro ⟨_, h, _⟩; cases h)
  | .inr x => decidable_of_iff (P x)
      ⟨fun h => ⟨x, rfl, h⟩, by rintro ⟨_, h, hp⟩; cases h; exact hp⟩

/-- A field of the fermion pairing as a number: the vertex, or `N` for the external field. -/
def fieldNumber : Fin 1 ⊕ Wick.FermionVertex κ → ℕ
  | .inl _ => N
  | .inr v => v.1.val

theorem fieldNumber_injective : Function.Injective (fieldNumber (κ := κ)) := by
  rintro (i | v) (j | w) h
  · rw [Subsingleton.elim i j]
  · exact absurd h (Nat.ne_of_gt w.1.isLt)
  · exact absurd h (Nat.ne_of_lt v.1.isLt)
  · exact congrArg Sum.inr (Subtype.ext (Fin.ext h))

/-- The first `n` fields met by following the fermion pairing from `x`. -/
def walk (C : Contraction 1 1 κ) : ℕ → Fin 1 ⊕ Wick.FermionVertex κ → List ℕ
  | 0, _ => []
  | n + 1, x => fieldNumber x :: walk C n (C.1.1 x)

theorem mem_walk {n m : ℕ} {x : Fin 1 ⊕ Wick.FermionVertex κ} :
    m ∈ walk C n x ↔ ∃ i < n, fieldNumber ((C.1.1 ^ i) x) = m := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, h⟩)
      · exact ⟨0, n.succ_pos, rfl⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, by rwa [pow_succ, Equiv.Perm.mul_apply]⟩
    · rintro ⟨_ | i, hi, h⟩
      · exact .inl h.symm
      · exact .inr ⟨i, Nat.lt_of_succ_lt_succ hi, by rwa [pow_succ, Equiv.Perm.mul_apply] at h⟩

/-- Following the pairing for `N + 1` steps meets the whole cycle. -/
theorem mem_walk_iff {x y : Fin 1 ⊕ Wick.FermionVertex κ} :
    fieldNumber y ∈ walk C (N + 1) x ↔ C.1.1.SameCycle x y := by
  classical
  rw [mem_walk]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i, by simpa using fieldNumber_injective h⟩
  · intro h
    by_cases hx : C.1.1 x = x
    · refine ⟨0, N.succ_pos, ?_⟩
      rw [pow_zero, Equiv.Perm.one_apply, h.eq_of_left hx]
    · obtain ⟨i, hi, e⟩ := h.exists_pow_eq_of_mem_support (Equiv.Perm.mem_support.mpr hx)
      refine ⟨i, hi.trans_le ((Finset.card_le_univ _).trans ?_), by rw [e]⟩
      rw [Fintype.card_sum, Fintype.card_fin, add_comm]
      exact Nat.add_le_add_right ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N)) 1

instance decidableOpen (C : Contraction 1 1 κ) (t : Fin N) : Decidable (OnOpenLine C t) :=
  decidable_of_iff (t.val ∈ walk C (N + 1) (.inl 0)) (by
    constructor
    · intro h
      obtain ⟨i, hi, e⟩ := mem_walk.mp h
      rcases hv : (C.1.1 ^ i) (.inl 0) with j | v
      · rw [hv] at e
        exact absurd e (Nat.ne_of_gt t.isLt)
      · rw [hv] at e
        exact ⟨v, Fin.ext e, ⟨i, by simpa using hv⟩⟩
    · rintro ⟨v, rfl, h⟩
      exact mem_walk_iff.mpr h)

/-- The vertices of the element of `s`, as numbers. -/
def members (C : Contraction 1 1 κ) (s : Fin N) : List ℕ :=
  if h : κ s ≠ .photonCt then walk C (N + 1) (.inr ⟨s, h⟩) else [s.val]

instance decidableSame (C : Contraction 1 1 κ) (s t : Fin N) : Decidable (SameElement C s t) :=
  decidable_of_iff (t.val ∈ members C s) (by
    unfold members
    split
    · rename_i hs
      constructor
      · intro h
        obtain ⟨i, hi, e⟩ := mem_walk.mp h
        rcases hv : (C.1.1 ^ i) (.inr ⟨s, hs⟩) with j | v
        · rw [hv] at e
          exact absurd e (Nat.ne_of_gt t.isLt)
        · rw [hv] at e
          exact .inr ⟨_, v, rfl, Fin.ext e, ⟨i, by simpa using hv⟩⟩
      · rintro (rfl | ⟨v, w, rfl, rfl, h⟩)
        · exact mem_walk_iff.mpr (Equiv.Perm.SameCycle.refl _ _)
        · exact mem_walk_iff.mpr h
    · rename_i hs
      rw [List.mem_singleton]
      constructor
      · exact fun h => .inl (Fin.ext h)
      · rintro (rfl | ⟨v, w, rfl, rfl, h⟩)
        · rfl
        · exact (hs v.2).elim)

/-- One step of the search: from `x`, which must be off the open line and in an element of order
`2k`, to the other end `y` of this element. -/
def Step (C : Contraction 1 1 κ) (g : Graded.Grading κ) (k : ℕ) (x : Wick.PhotonSlot κ)
    (P : Wick.PhotonSlot κ → Prop) : Prop :=
  ¬ OnOpenLine C x.1 ∧ ∑ t ∈ Finset.univ.filter (SameElement C x.1), vertexOrder g t = 2 * k ∧
    ∃ y : Wick.PhotonSlot κ, x ≠ y ∧ SameElement C x.1 y.1 ∧
      (∀ z : Wick.PhotonSlot κ, SameElement C x.1 z.1 → z ≠ x → z ≠ y →
        ∃ z' : Wick.PhotonSlot κ, C.1.2 (.inr z) = .inr z' ∧ SameElement C x.1 z'.1) ∧
      ∃ x' : Wick.PhotonSlot κ, C.1.2 (.inr y) = .inr x' ∧ P x'

instance (k : ℕ) (x : Wick.PhotonSlot κ) (P : Wick.PhotonSlot κ → Prop) [DecidablePred P] :
    Decidable (Step C g k x P) := by unfold Step; infer_instance

theorem step_iff {k : ℕ} {x : Wick.PhotonSlot κ} {P : Wick.PhotonSlot κ → Prop} :
    Step C g k x P ↔ ∃ y x', IsVPElement C g k x y ∧ C.1.2 (.inr y) = .inr x' ∧ P x' := by
  have e : ∀ m : ℕ, ∑ t ∈ Finset.univ.filter (SameElement C x.1), vertexOrder g t = m ↔
      @Finset.sum _ _ _ (@Finset.filter _ (SameElement C x.1)
        (fun _ => Classical.propDecidable _) Finset.univ) (vertexOrder g) = m := by
    intro m
    convert Iff.rfl
  unfold Step IsVPElement
  rw [e]
  constructor
  · rintro ⟨ho, hs, y, hxy, hy, hz, x', hx', hp⟩
    exact ⟨y, x', ⟨ho, hxy, hy, hz, hs⟩, hx', hp⟩
  · rintro ⟨y, x', ⟨ho, hxy, hy, hz, hs⟩, hx', hp⟩
    exact ⟨ho, hs, y, hxy, hy, hz, x', hx', hp⟩

/-- A photon line that leaves the open line and comes back through one element of order `2k`. -/
def OneStep (C : Contraction 1 1 κ) (g : Graded.Grading κ) (k : ℕ) : Prop :=
  ∃ s : Wick.PhotonSlot κ, OnOpenLine C s.1 ∧ ∃ x, C.1.2 (.inr s) = .inr x ∧
    Step C g k x fun t => OnOpenLine C t.1 ∧ ∀ v : Fin N, OnOpenLine C v ∨ SameElement C x.1 v

/-- The same through two different elements of orders `2k` and `2k'`. -/
def TwoSteps (C : Contraction 1 1 κ) (g : Graded.Grading κ) (k k' : ℕ) : Prop :=
  ∃ s : Wick.PhotonSlot κ, OnOpenLine C s.1 ∧ ∃ x, C.1.2 (.inr s) = .inr x ∧
    Step C g k x fun x' => ¬ SameElement C x.1 x'.1 ∧
      Step C g k' x' fun t => OnOpenLine C t.1 ∧
        ∀ v : Fin N, OnOpenLine C v ∨ SameElement C x.1 v ∨ SameElement C x'.1 v

instance (k : ℕ) : Decidable (OneStep C g k) := by unfold OneStep; infer_instance
instance (k k' : ℕ) : Decidable (TwoSteps C g k k') := by unfold TwoSteps; infer_instance

theorem isSetIIa_iff : IsSetIIa C g ↔ OneStep C g 2 := by
  simp only [IsSetIIa, OneStep, step_iff]
  constructor
  · rintro ⟨s, x, y, t, hs, hx, he, hy, ht, hv⟩
    exact ⟨s, hs, x, hx, y, t, he, hy, ht, hv⟩
  · rintro ⟨s, hs, x, hx, y, t, he, hy, ht, hv⟩
    exact ⟨s, x, y, t, hs, hx, he, hy, ht, hv⟩

theorem isSetIIc_iff : IsSetIIc C g ↔ TwoSteps C g 1 1 := by
  simp only [IsSetIIc, TwoSteps, step_iff]
  constructor
  · rintro ⟨s, x, y, x', y', t, hs, hx, he, hy, hn, he', hy', ht, hv⟩
    exact ⟨s, hs, x, hx, y, x', he, hy, hn, y', t, he', hy', ht, hv⟩
  · rintro ⟨s, hs, x, hx, y, x', he, hy, hn, y', t, he', hy', ht, hv⟩
    exact ⟨s, x, y, x', y', t, hs, hx, he, hy, hn, he', hy', ht, hv⟩

theorem isSetIb_iff : IsSetIb C g ↔ TwoSteps C g 1 2 := by
  simp only [IsSetIb, TwoSteps, step_iff]
  constructor
  · rintro ⟨s, x, y, x', y', t, hs, hx, he, hy, hn, he', hy', ht, hv⟩
    exact ⟨s, hs, x, hx, y, x', he, hy, hn, y', t, he', hy', ht, hv⟩
  · rintro ⟨s, hs, x, hx, y, x', he, hy, hn, y', t, he', hy', ht, hv⟩
    exact ⟨s, x, y, x', y', t, hs, hx, he, hy, hn, he', hy', ht, hv⟩

instance : Decidable (IsSetIIa C g) := decidable_of_iff _ isSetIIa_iff.symm
instance : Decidable (IsSetIIc C g) := decidable_of_iff _ isSetIIc_iff.symm
instance : Decidable (IsSetIb C g) := decidable_of_iff _ isSetIb_iff.symm

end QED.FourLoop

end
