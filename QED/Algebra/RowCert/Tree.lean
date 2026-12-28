/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Arith
public import QED.Algebra.RowCert.Core
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Certificates by rows: the sum over the labels of a tree

The tree of residues stands for a sum over its labels. What a residue stands for is a parameter:
for an additive commutative group `A`, the proposition `P k v a` says that the number `v` at the
label `k` stands for the element `a`. A typical choice is `a = f I(k)` for a polynomial `f` with
bounded coefficients whose value at a large point is `v` up to the modulus and the tag.

`Rep P t a` says that the tree `t` stands for `a`: this is a sum of elements, one for each entry. It
is neither assumed that the labels are different, nor that a label is in the bucket of its hash
value. The proofs keep the hash value as a variable: the unification must not unfold `hash L`, since
the constant in it is of size `2 ^ 64`.

* `R.add_eq`, `Rep.ins`: adding a number to the residue of a label adds an element to the sum.
* `R.take_eq`, `Rep.take`: a label is taken out of the tree with its part of the sum.
* `rep_empty`: the empty tree stands for zero.
* `Rep.same`: if a tree is accepted at the end of a piece, then it stands for the same sum modulo a
  given subgroup `N`.
* `Rep.same_empty`: if it is accepted as empty, then its sum lies in `N`.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open CompactCert (force force_eq rec_eq)

/-- The tree `t` stands for the element `a`: the sum over all entries `k`, `v` of elements for which
they stand by `P`. -/
inductive Rep {A : Type*} [AddCommGroup A] (P : ℕ → ℕ → A → Prop) : R → A → Prop
  | nil : Rep P .nil 0
  | cons {k v : ℕ} {r : R} {a b : A} : P k v a → Rep P r b → Rep P (.cons k v r) (a + b)
  | nd {i : ℕ} {l r : R} {a b : A} : Rep P l a → Rep P r b → Rep P (.nd i l r) (a + b)

namespace R

/-! ### The operations as functions -/

/-- The side of a label with the hash value `h` at a node with the bit `b`: `true` for the left
side. -/
def side (h : ℕ) : ℕ → Bool := fun b => Nat.beq (Nat.land h b) (nat_lit 0)

/-- The tree after the addition of `v` at the label `L`. At a node with the bit `b` the label is on
the left side if `g b = true`. -/
def ins (g : ℕ → Bool) (L v : ℕ) : R → R
  | nil => cons L v nil
  | cons k w r => if L = k then cons k (w + v) r else cons k w (ins g L v r)
  | nd b l r => if g b = true then nd b (ins g L v l) r else nd b l (ins g L v r)

/-- The residue which is found for the label `L`. -/
def val (g : ℕ → Bool) (L : ℕ) : R → ℕ
  | nil => 0
  | cons k w r => if L = k then w else val g L r
  | nd b l r => if g b = true then val g L l else val g L r

/-- The tree without the entry which is found for the label `L`. -/
def del (g : ℕ → Bool) (L : ℕ) : R → R
  | nil => nil
  | cons k w r => if L = k then r else cons k w (del g L r)
  | nd b l r => if g b = true then nd b (del g L l) r else nd b l (del g L r)

/-- The case distinction `Nat.beq` as one with an equation. -/
private theorem rec_beq {α : Type*} (a b : ℕ) (t e : α) :
    (Bool.rec (motive := fun _ => α) e t (Nat.beq a b) : α) = if a = b then t else e := by
  by_cases h : a = b
  · have e' : Nat.beq a b = true := by rw [Nat.beq_eq]; exact h
    rw [e', ite_eq_left h]
  · have e' : Nat.beq a b = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
    rw [e', ite_eq_right h]

private theorem add_aux (g : ℕ → Bool) (L v : ℕ) (t : R) (k : R → Bool) :
    R.rec (motive := fun _ => (R → Bool) → Bool) (fun k => k (.cons L v .nil))
      (fun L' v' t ih k => cif Nat.beq L L' then k (.cons L' (Nat.add v' v) t)
        else ih fun t' => k (.cons L' v' t'))
      (fun b l r il ir k => cif g b then il fun l' => k (.nd b l' r)
        else ir fun r' => k (.nd b l r')) t k = k (t.ins g L v) := by
  induction t generalizing k with
  | nil => rfl
  | cons k' w r ih =>
    refine (rec_beq L k' _ _).trans ?_
    rw [ins]
    by_cases e : L = k'
    · rw [ite_eq_left e, ite_eq_left e]
      rfl
    · rw [ite_eq_right e, ite_eq_right e]
      exact ih _
  | nd b l r il ir =>
    refine (rec_eq (g b) _ _).trans ?_
    rw [ins]
    by_cases e : g b = true
    · rw [ite_eq_left e, ite_eq_left e]
      exact il _
    · rw [ite_eq_right e, ite_eq_right e]
      exact ir _

private theorem take_aux (g : ℕ → Bool) (L : ℕ) (t : R) (k : ℕ → R → Bool) :
    R.rec (motive := fun _ => (Nat → R → Bool) → Bool) (fun k => k (nat_lit 0) .nil)
      (fun L' v' t ih k => cif Nat.beq L L' then k v' t else ih fun v t' => k v (.cons L' v' t'))
      (fun b l r il ir k => cif g b then il fun v l' => k v (.nd b l' r)
        else ir fun v r' => k v (.nd b l r')) t k = k (t.val g L) (t.del g L) := by
  induction t generalizing k with
  | nil => rfl
  | cons k' w r ih =>
    refine (rec_beq L k' _ _).trans ?_
    rw [val, del]
    by_cases e : L = k'
    · rw [ite_eq_left e, ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]
      exact ih _
  | nd b l r il ir =>
    refine (rec_eq (g b) _ _).trans ?_
    rw [val, del]
    by_cases e : g b = true
    · rw [ite_eq_left e, ite_eq_left e, ite_eq_left e]
      exact il _
    · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]
      exact ir _

private theorem add_core (h L v : ℕ) (t : R) (k : R → Bool) :
    R.rec (motive := fun _ => (R → Bool) → Bool) (fun k => k (.cons L v .nil))
      (fun L' v' t ih k => cif Nat.beq L L' then k (.cons L' (Nat.add v' v) t)
        else ih fun t' => k (.cons L' v' t'))
      (fun b l r il ir k => cif Nat.beq (Nat.land h b) (nat_lit 0) then il fun l' => k (.nd b l' r)
        else ir fun r' => k (.nd b l r')) t k = k (t.ins (side h) L v) :=
  add_aux (side h) L v t k

private theorem take_core (h L : ℕ) (t : R) (k : ℕ → R → Bool) :
    R.rec (motive := fun _ => (Nat → R → Bool) → Bool) (fun k => k (nat_lit 0) .nil)
      (fun L' v' t ih k => cif Nat.beq L L' then k v' t else ih fun v t' => k v (.cons L' v' t'))
      (fun b l r il ir k => cif Nat.beq (Nat.land h b) (nat_lit 0)
        then il fun v l' => k v (.nd b l' r) else ir fun v r' => k v (.nd b l r')) t k =
      k (t.val (side h) L) (t.del (side h) L) :=
  take_aux (side h) L t k

/-- The addition continues with the tree `ins`. -/
theorem add_eq (L v : ℕ) (t : R) (k : R → Bool) :
    t.add L v k = k (t.ins (side (hash L)) L v) := by
  rw [add, force_eq]
  exact add_core (hash L) L v t k

/-- The removal of a label continues with the residue `val` and the tree `del`. -/
theorem take_eq (L : ℕ) (t : R) (k : ℕ → R → Bool) :
    t.take L k = k (t.val (side (hash L)) L) (t.del (side (hash L)) L) := by
  rw [take, force_eq]
  exact take_core (hash L) L t k

end R

/-! ### The sums -/

namespace Rep

variable {A : Type*} [AddCommGroup A] {P P' Q : ℕ → ℕ → A → Prop} {t s : R} {a b : A}

/-- What the entries stand for may be weakened. -/
theorem mono (h : ∀ k v a, P k v a → P' k v a) (ht : Rep P t a) : Rep P' t a := by
  induction ht with
  | nil => exact .nil
  | cons h₁ _ ih => exact .cons (h _ _ _ h₁) ih
  | nd _ _ il ir => exact .nd il ir

/-- **Addition.** At the label `L` a number `v` is added which stands for `b`. The meaning `P'` of
the entries after the addition may differ from `P`, for instance by a larger bound at the label
`L`. -/
theorem ins {L v : ℕ} (g : ℕ → Bool) (hb : P' L v b) (hL : ∀ w c, P L w c → P' L (w + v) (c + b))
    (hP : ∀ k w c, P k w c → P' k w c) (ht : Rep P t a) : Rep P' (t.ins g L v) (a + b) := by
  induction ht with
  | nil => rw [zero_add, ← add_zero b]; exact .cons hb .nil
  | @cons k w r c d h₁ h₂ ih =>
    rw [R.ins]
    split_ifs with e
    · subst e
      rw [add_right_comm]
      exact .cons (hL _ _ h₁) (h₂.mono hP)
    · rw [add_assoc]
      exact .cons (hP _ _ _ h₁) ih
  | @nd i l r c d h₁ h₂ il ir =>
    rw [R.ins]
    split_ifs
    · rw [add_right_comm]
      exact .nd il (h₂.mono hP)
    · rw [add_assoc]
      exact .nd (h₁.mono hP) ir

/-- **Removal.** The sum is the part of the label `L` and the sum of the other entries. If the label
is not found, then the residue and its part are zero. -/
theorem take (g : ℕ → Bool) (L : ℕ) (ht : Rep P t a) : ∃ b c, a = b + c ∧ Rep P (t.del g L) c ∧
    (P L (t.val g L) b ∨ t.val g L = 0 ∧ b = 0) := by
  induction ht with
  | nil => exact ⟨0, 0, (add_zero 0).symm, .nil, .inr ⟨rfl, rfl⟩⟩
  | @cons k w r c d h₁ h₂ ih =>
    rw [R.del, R.val]
    split_ifs with e
    · subst e
      exact ⟨c, d, rfl, h₂, .inl h₁⟩
    · obtain ⟨b, c', rfl, h₃, h₄⟩ := ih
      exact ⟨b, c + c', add_left_comm _ _ _, .cons h₁ h₃, h₄⟩
  | @nd i l r c d h₁ h₂ il ir =>
    rw [R.del, R.val]
    split_ifs
    · obtain ⟨b, c', rfl, h₃, h₄⟩ := il
      exact ⟨b, c' + d, add_assoc _ _ _, .nd h₃ h₂, h₄⟩
    · obtain ⟨b, c', rfl, h₃, h₄⟩ := ir
      exact ⟨b, c + c', add_left_comm _ _ _, .nd h₁ h₃, h₄⟩

end Rep

/-- **The empty tree** stands for zero, and for nothing else. -/
theorem rep_empty {A : Type*} [AddCommGroup A] {P : ℕ → ℕ → A → Prop} (n : ℕ) {a : A} :
    Rep P (R.empty n) a ↔ a = 0 := by
  rw [R.empty]
  generalize nat_lit 1 = b
  induction n generalizing a b with
  | zero => exact ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩
  | succ n ih =>
    dsimp only
    rw [force_eq]
    constructor
    · rintro (_ | _ | ⟨h₁, h₂⟩)
      rw [(ih _).1 h₁, (ih _).1 h₂, add_zero]
    · rintro rfl
      rw [← add_zero (0 : A)]
      exact .nd ((ih _).2 rfl) ((ih _).2 rfl)

/-! ### The end of a piece -/

private theorem and_of_rec {b t : Bool}
    (h : (Bool.rec (motive := fun _ => Bool) false t b) = true) : b = true ∧ t = true := by
  cases b
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

private theorem same_nd (c : Cfg) (i i' : ℕ) (l r l' r' : R) :
    c.same (.nd i l r) (.nd i' l' r') =
      cif Nat.beq i i' then Bool.and (c.same l l') (c.same r r') else false := rfl

private theorem same_cons (c : Cfg) (k w k' w' : ℕ) (r s : R) :
    c.same (.cons k w r) (.cons k' w' s) = cif c.isZ w then c.same r (.cons k' w' s) else
      cif Nat.beq k k' then cif Nat.beq (Nat.mod w c.M) w' then
        cif Nat.blt (Nat.mod w' T64) (nat_lit 4611686018427387904) then c.same r s
        else false else false else false := rfl

namespace Rep

variable {A : Type*} [AddCommGroup A] {P P' : ℕ → ℕ → A → Prop} {t s : R} {a : A} {c : Cfg}
  {N : AddSubgroup A}

/-- **Comparison with a state.** If the tree `t` is accepted with the state `s`, then `s` stands for
the same element up to an element of `N`. The entries of `s` are the residues modulo `c.M` which are
not zero, and their tags are below `2 ^ 62`. -/
theorem same (hN : ∀ k v b, P k v b → c.isZ v = true → b ∈ N)
    (hP : ∀ k v b, P k v b → v % c.M % 2 ^ 64 < 2 ^ 62 → P' k (v % c.M) b) (ht : Rep P t a)
    (h : c.same t s = true) : ∃ b, Rep P' s b ∧ a - b ∈ N := by
  induction ht generalizing s with
  | nil =>
    cases s with
    | nil => exact ⟨0, .nil, by rw [sub_zero]; exact N.zero_mem⟩
    | cons => exact absurd h Bool.false_ne_true
    | nd => exact absurd h Bool.false_ne_true
  | @cons k w r d e h₁ h₂ ih =>
    by_cases hz : c.isZ w = true
    · have h' : c.same r s = true := by
        rw [Cfg.same] at h ⊢
        dsimp only at h
        rwa [hz] at h
      obtain ⟨b, h₃, h₄⟩ := ih h'
      refine ⟨b, h₃, ?_⟩
      rw [add_sub_assoc]
      exact N.add_mem (hN _ _ _ h₁ hz) h₄
    · rw [Bool.not_eq_true] at hz
      cases s with
      | nil => rw [Cfg.same] at h; dsimp only at h; rw [hz] at h; exact absurd h Bool.false_ne_true
      | nd => rw [Cfg.same] at h; dsimp only at h; rw [hz] at h; exact absurd h Bool.false_ne_true
      | cons k' w' s' =>
        rw [same_cons, hz] at h
        obtain ⟨e₁, h₅⟩ := and_of_rec h
        obtain ⟨e₂, h₆⟩ := and_of_rec h₅
        obtain ⟨e₃, h₇⟩ := and_of_rec h₆
        obtain rfl := Nat.eq_of_beq_eq_true e₁
        obtain rfl := Nat.eq_of_beq_eq_true e₂
        obtain ⟨b, h₃, h₄⟩ := ih h₇
        refine ⟨d + b, .cons (hP _ _ _ h₁ (Nat.blt_eq.mp e₃)) h₃, ?_⟩
        rw [add_sub_add_left_eq_sub]
        exact h₄
  | @nd i l r d e h₁ h₂ il ir =>
    cases s with
    | nil => exact absurd h Bool.false_ne_true
    | cons => exact absurd h Bool.false_ne_true
    | nd i' l' r' =>
      rw [same_nd] at h
      obtain ⟨hi, h'⟩ := and_of_rec h
      obtain rfl := Nat.eq_of_beq_eq_true hi
      rw [Bool.and_eq_true] at h'
      obtain ⟨b, h₃, h₄⟩ := il h'.1
      obtain ⟨b', h₅, h₆⟩ := ir h'.2
      refine ⟨b + b', .nd h₃ h₅, ?_⟩
      rw [add_sub_add_comm]
      exact N.add_mem h₄ h₆

/-- **The end of the last piece.** If the tree is accepted with the empty tree as the state, then it
stands for an element of `N`. -/
theorem same_empty {n : ℕ} (hN : ∀ k v b, P k v b → c.isZ v = true → b ∈ N) (ht : Rep P t a)
    (h : c.same t (R.empty n) = true) : a ∈ N := by
  obtain ⟨b, h₁, h₂⟩ := ht.same (P' := fun _ _ _ => True) hN (fun _ _ _ _ _ => trivial) h
  rwa [(rep_empty n).1 h₁, sub_zero] at h₂

end Rep

end QED.Algebra.RowCert
