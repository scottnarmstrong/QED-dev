/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertStatement

/-!
# Splicing a new fermion slot into a Wick pairing
-/

@[expose] public section

open Equiv Finset
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {A : Type}

/-- Extend a pairing by one fixed fermion slot. -/
def extendPerm (σ : Perm A) : Perm (A ⊕ Unit) :=
  Equiv.sumCongr σ (Equiv.refl Unit)

/-- Insert the new slot between a and its successor in the original fermion pairing. -/
def splicePerm (σ : Perm A) (a : A) : Perm (A ⊕ Unit) :=
  Equiv.swap (.inl (σ a)) (.inr ()) * extendPerm σ

/-- The original predecessor is paired with the new vertex. -/
@[simp] theorem splice_at (σ : Perm A) (a : A) :
    splicePerm σ a (.inl a) = .inr () := by
  simp [splicePerm, extendPerm, Perm.mul_apply]

/-- The new vertex is paired with the original successor. -/
@[simp] theorem splice_new (σ : Perm A) (a : A) :
    splicePerm σ a (.inr ()) = .inl (σ a) := by
  simp [splicePerm, extendPerm, Perm.mul_apply]

/-- All other pairings of the old slots are preserved. -/
theorem splice_other (σ : Perm A) {a b : A} (h : b ≠ a) :
    splicePerm σ a (.inl b) = .inl (σ b) := by
  simp only [splicePerm, Perm.mul_apply, extendPerm, Equiv.sumCongr_apply, Sum.map_inl]
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp)]

/-- The transposition that inserts a fermion slot changes the sign of the permutation.
The additional bilinear in the Wick expansion changes the sign once more. -/
theorem splice_sign [Fintype A] (σ : Perm A) (a : A) :
    Equiv.Perm.sign (splicePerm σ a) = -Equiv.Perm.sign σ := by
  simp [splicePerm, extendPerm, Equiv.Perm.sign_swap (show
    (Sum.inl (σ a) : A ⊕ Unit) ≠ .inr () by simp), Equiv.Perm.sign_sumCongr]

/-- The original pairing and the insertion site are uniquely determined by the
enlarged pairing. -/
theorem splice_injective : Function.Injective (fun p : Perm A × A => splicePerm p.1 p.2) := by
  intro p q h
  obtain ⟨σ, a⟩ := p
  obtain ⟨τ, b⟩ := q
  change splicePerm σ a = splicePerm τ b at h
  have hab : a = b := by
    have ha := congrArg (fun s : Perm (A ⊕ Unit) => s (.inl a)) h
    rw [splice_at] at ha
    by_contra hn
    rw [splice_other τ hn] at ha
    cases ha
  subst b
  have hsa : σ a = τ a := Sum.inl.inj (by
    simpa only [splice_new] using congrArg (fun s : Perm (A ⊕ Unit) => s (.inr ())) h)
  have hστ : σ = τ := by
    ext x
    by_cases hx : x = a
    · simpa only [hx] using hsa
    · exact Sum.inl.inj (by
        simpa only [splice_other _ hx] using
          congrArg (fun s : Perm (A ⊕ Unit) => s (.inl x)) h)
  subst τ
  rfl

private def fixedRestriction (τ : Perm (A ⊕ Unit)) (h : τ (.inr ()) = .inr ()) : Perm A :=
  Equiv.ofBijective (fun a => (τ (.inl a)).getLeft (by
    cases he : τ (.inl a) with
    | inl b => rfl
    | inr u =>
      have hs : (Sum.inl a : A ⊕ Unit) = .inr () := τ.injective (by
        rw [he, h, Subsingleton.elim u ()])
      cases hs)) (by
    constructor
    · intro a b hab
      have ha : (τ (.inl a)).isLeft := by
        cases he : τ (.inl a) with
        | inl c => rfl
        | inr u =>
          have hh : (Sum.inl a : A ⊕ Unit) = .inr () := τ.injective (by
            rw [he, h, Subsingleton.elim u ()])
          cases hh
      have hb : (τ (.inl b)).isLeft := by
        cases he : τ (.inl b) with
        | inl c => rfl
        | inr u =>
          have hh : (Sum.inl b : A ⊕ Unit) = .inr () := τ.injective (by
            rw [he, h, Subsingleton.elim u ()])
          cases hh
      exact Sum.inl.inj (τ.injective ((Sum.inl_getLeft _ ha).symm.trans
        ((congrArg Sum.inl hab).trans (Sum.inl_getLeft _ hb))))
    · intro b
      cases he : τ.symm (.inl b) with
      | inl a =>
        have ha : τ (.inl a) = .inl b := by rw [← he, Equiv.apply_symm_apply]
        refine ⟨a, ?_⟩
        exact Sum.inl.inj ((Sum.inl_getLeft _ _).trans ha)
      | inr u =>
        have ha : τ (.inr ()) = .inl b := by
          rw [← Subsingleton.elim u (), ← he, Equiv.apply_symm_apply]
        rw [h] at ha
        cases ha)

private theorem fixedRestriction_extend (τ : Perm (A ⊕ Unit))
    (h : τ (.inr ()) = .inr ()) : extendPerm (fixedRestriction τ h) = τ := by
  ext x
  rcases x with a | u
  · unfold extendPerm fixedRestriction
    exact Sum.inl_getLeft _ _
  · have hu : u = () := Subsingleton.elim _ _
    subst u
    simpa [extendPerm] using h.symm

/-- Every fermion pairing in which the new slot is not a one-vertex loop comes from
inserting it at exactly one position in a pairing of the old slots. -/
theorem splice_surjective (τ : Perm (A ⊕ Unit)) (h : τ (.inr ()) ≠ .inr ()) :
    ∃ (σ : Perm A) (a : A), splicePerm σ a = τ := by
  cases hb : τ (.inr ()) with
  | inr u => exact absurd (by rw [hb, Subsingleton.elim u ()]) h
  | inl b =>
    let p : Perm (A ⊕ Unit) := Equiv.swap (.inl b) (.inr ()) * τ
    have hp : p (.inr ()) = .inr () := by simp [p, Perm.mul_apply, hb]
    let σ := fixedRestriction p hp
    have hs : extendPerm σ = p := fixedRestriction_extend p hp
    let a := σ.symm b
    have ha : σ a = b := σ.apply_symm_apply b
    refine ⟨σ, a, ?_⟩
    rw [splicePerm, ha, hs]
    simp [p, ← mul_assoc]

/-- Splicing is a bijection between a pairing with a marked slot and an enlarged
pairing with the new slot on a cycle of length at least two. -/
def spliceEquiv : (Perm A × A) ≃ {τ : Perm (A ⊕ Unit) // τ (.inr ()) ≠ .inr ()} :=
  Equiv.ofBijective (fun p => ⟨splicePerm p.1 p.2, by simp⟩) (by
    constructor
    · intro p q h
      exact splice_injective (congrArg Subtype.val h)
    · intro τ
      obtain ⟨σ, a, h⟩ := splice_surjective τ.1 τ.2
      exact ⟨(σ, a), Subtype.ext h⟩)

private theorem splice_step (σ : Perm A) (a b : A) :
    (splicePerm σ a).SameCycle (.inl b) (.inl (σ b)) := by
  by_cases h : b = a
  · subst b
    have hs := Equiv.Perm.SameCycle.refl (splicePerm σ a) (.inl a)
    have h₁ := hs.apply_right
    rw [splice_at] at h₁
    have h₂ := h₁.apply_right
    simpa only [splice_new] using h₂
  · have hh := (Equiv.Perm.SameCycle.refl (splicePerm σ a) (.inl b)).apply_right
    rwa [splice_other σ h] at hh

private def eraseSlot (a : A) : A ⊕ Unit → A := Sum.elim id (fun _ => a)

private theorem erase_step (σ : Perm A) (a : A) (x : A ⊕ Unit) :
    σ.SameCycle (eraseSlot a x) (eraseSlot a (splicePerm σ a x)) := by
  rcases x with b | u
  · by_cases h : b = a
    · subst b
      rw [splice_at]
      exact Equiv.Perm.SameCycle.refl σ _
    · rw [splice_other σ h]
      exact (Equiv.Perm.SameCycle.refl σ _).apply_right
  · have hu : u = () := Subsingleton.elim _ _
    subst u
    rw [splice_new]
    exact (Equiv.Perm.SameCycle.refl σ _).apply_right

/-- Two old slots are on the same fermion cycle before insertion if and only if
they are on the same fermion cycle after insertion. -/
theorem splice_sameCycle [Finite A] (σ : Perm A) (a b c : A) :
    (splicePerm σ a).SameCycle (.inl b) (.inl c) ↔ σ.SameCycle b c := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have hh (j : ℕ) : σ.SameCycle (eraseSlot a (.inl b))
        (eraseSlot a ((splicePerm σ a ^ j) (.inl b))) := by
      induction j with
      | zero => exact Equiv.Perm.SameCycle.refl σ _
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans (erase_step σ a _)
    have h' := hh n
    rw [hn] at h'
    exact h'
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (splice_step σ a _)

/-- The new slot belongs to the cycle of its predecessor. No extra fermion
cycle has been introduced. -/
theorem splice_new_cycle (σ : Perm A) (a : A) :
    (splicePerm σ a).SameCycle (.inl a) (.inr ()) := by
  have h := (Equiv.Perm.SameCycle.refl (splicePerm σ a) (.inl a)).apply_right
  rwa [splice_at] at h

end

end QED.Textbook.Insertion

end
