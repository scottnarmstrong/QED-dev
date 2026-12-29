/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Steps

/-!
# Words of slashed vectors and indices

The value of a word is a product of the matrices of its letters: `1 + v` for a line with the
momentum `v`, and the matrix of an index for a vertex. Some of the indices are summed.

* `Item`, `itemVal`, `wordVal`: the letters, their matrices, and the product;
* `sumOver`: the sum over the values of a list of indices;
* `sumOver_side`: a matrix from one of the two sides;
* `sumOver_rename`, `sumOver_fresh`: another name for an index.
-/

@[expose] public section

open Finset QED.FourLoop.TraceBlade

namespace QED.FourLoop.LineTrace

/-- A line with a momentum, given by its components in the generators, or an index. -/
inductive Item
  | line (v : List (ℕ × ℤ))
  | idx (q : ℕ)
  deriving DecidableEq

/-- The index `p` gets the name `q`. -/
def Item.rename (p q : ℕ) : Item → Item
  | .line v => .line v
  | .idx r => if r = p then .idx q else .idx r

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] (G : Gammas R A D)
  (ι : R) (P : ℕ → Fin D → R)

/-- The matrix of a letter. -/
def itemVal (β : ℕ → Fin D) : Item → A
  | .line v => 1 + G.slash (vector P v)
  | .idx q => G.slash (unitV ι (β q))

/-- The product of the matrices of a word. -/
def wordVal (w : List Item) (β : ℕ → Fin D) : A := (w.map (itemVal G ι P β)).prod

/-- The sum over the values of the indices in a list. -/
def sumOver {A : Type*} [AddCommMonoid A] {D : ℕ} :
    List ℕ → ((ℕ → Fin D) → A) → (ℕ → Fin D) → A
  | [], f, β => f β
  | q :: Q, f, β => ∑ a, sumOver Q f (Function.update β q a)

variable {G ι P}

/-- The word with a new letter at one of its ends. -/
def push (s : Bool) (z : Item) (w : List Item) : List Item := if s then z :: w else w ++ [z]

/-- The product of a word with a new letter at one end is the product from this side of the old
product with the matrix of the letter. -/
theorem wordVal_push (s : Bool) (z : Item) (w : List Item) (β : ℕ → Fin D) :
    wordVal G ι P (push s z w) β = sideMul s (wordVal G ι P w β) (itemVal G ι P β z) := by
  cases s
  · simp only [push, wordVal, sideMul, Bool.false_eq_true, ite_false, List.map_append,
      List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  · simp only [push, wordVal, sideMul, ite_true, List.map_cons, List.prod_cons]

/-- The product from one side of a sum with `y` is the sum of the products. -/
theorem sideMul_sum_left {B κ : Type*} [Ring B] (s : Bool) (S : Finset κ) (y : B) (f : κ → B) :
    sideMul s (∑ a ∈ S, f a) y = ∑ a ∈ S, sideMul s (f a) y := by
  cases s
  · exact sum_mul S f y
  · exact mul_sum S f y

/-- A matrix from one side that depends only on indices that are not summed. -/
theorem sumOver_side (s : Bool) (Q : List ℕ) (f y : (ℕ → Fin D) → A)
    (hy : ∀ q ∈ Q, ∀ β a, y (Function.update β q a) = y β) (β : ℕ → Fin D) :
    sumOver Q (fun β => sideMul s (f β) (y β)) β = sideMul s (sumOver Q f β) (y β) := by
  induction Q generalizing β with
  | nil => rfl
  | cons q Q ih =>
    rw [sumOver, sumOver, sideMul_sum_left]
    exact sum_congr rfl fun a _ => by
      rw [ih (fun q hq => hy q (List.mem_cons_of_mem _ hq)), hy q List.mem_cons_self]

/-- The matrix of a line does not depend on the values of the indices. -/
theorem itemVal_line_update (v : List (ℕ × ℤ)) (β : ℕ → Fin D) (q : ℕ) (a : Fin D) :
    itemVal G ι P (Function.update β q a) (.line v) = itemVal G ι P β (.line v) := rfl

/-- The matrix of an index `r` does not depend on the value of another index. -/
theorem itemVal_idx_update {q r : ℕ} (h : r ≠ q) (β : ℕ → Fin D) (a : Fin D) :
    itemVal G ι P (Function.update β q a) (.idx r) = itemVal G ι P β (.idx r) := by
  rw [itemVal, itemVal, Function.update_of_ne h]

/-- A new line. -/
theorem sumOver_line (s : Bool) (v : List (ℕ × ℤ)) (Q : List ℕ) (w : List Item)
    (β : ℕ → Fin D) : sumOver Q (wordVal G ι P (push s (.line v) w)) β =
      sideMul s (sumOver Q (wordVal G ι P w) β) (1 + G.slash (vector P v)) := by
  rw [show wordVal G ι P (push s (.line v) w) = fun β =>
    sideMul s (wordVal G ι P w β) (itemVal G ι P β (.line v)) from
      funext fun β => wordVal_push s _ w β]
  exact sumOver_side s Q _ _ (fun _ _ _ _ => rfl) β

/-- A new index that is not summed. -/
theorem sumOver_idx (s : Bool) {q : ℕ} {Q : List ℕ} (hq : q ∉ Q) (w : List Item)
    (β : ℕ → Fin D) : sumOver Q (wordVal G ι P (push s (.idx q) w)) β =
      sideMul s (sumOver Q (wordVal G ι P w) β) (G.slash (unitV ι (β q))) := by
  rw [show wordVal G ι P (push s (.idx q) w) = fun β =>
    sideMul s (wordVal G ι P w β) (itemVal G ι P β (.idx q)) from
      funext fun β => wordVal_push s _ w β]
  exact sumOver_side s Q _ _ (fun r hr β a => itemVal_idx_update (fun e : q = r => hq (e ▸ hr))
    β a) β

/-- A new index that is summed. -/
theorem sumOver_close (s : Bool) {q : ℕ} {Q : List ℕ} (hq : q ∉ Q) (w : List Item)
    (β : ℕ → Fin D) : sumOver (q :: Q) (wordVal G ι P (push s (.idx q) w)) β =
      ∑ a, sideMul s (sumOver Q (wordVal G ι P w) (Function.update β q a))
        (G.slash (unitV ι a)) := by
  rw [sumOver]
  exact sum_congr rfl fun a _ => by rw [sumOver_idx s hq, Function.update_self]

/-- The indices of a word. -/
def indices (w : List Item) : List ℕ := w.filterMap fun z => match z with
  | .line _ => none
  | .idx q => some q

/-- The value does not depend on an index that does not occur. -/
theorem sumOver_indep {q : ℕ} {Q : List ℕ} {w : List Item} (hw : q ∉ indices w)
    (β : ℕ → Fin D) (a : Fin D) : sumOver Q (wordVal G ι P w) (Function.update β q a) =
      sumOver Q (wordVal G ι P w) β := by
  have h0 (β : ℕ → Fin D) (a : Fin D) :
      wordVal G ι P w (Function.update β q a) = wordVal G ι P w β := by
    rw [wordVal, wordVal]
    congr 1
    refine List.map_congr_left fun z hz => ?_
    cases z with
    | line v => rfl
    | idx r =>
      refine itemVal_idx_update (fun e => hw ?_) β a
      exact List.mem_filterMap.mpr ⟨_, hz, by rw [e]⟩
  induction Q generalizing β a with
  | nil => exact h0 β a
  | cons r Q ih =>
    rw [sumOver, sumOver]
    refine sum_congr rfl fun c _ => ?_
    by_cases e : r = q
    · rw [e, Function.update_idem]
    · rw [Function.update_comm (Ne.symm e), ih]

/-- An index that is summed around a word. -/
theorem sumOver_around {q : ℕ} {Q : List ℕ} {w : List Item} (hq : q ∉ Q) (hw : q ∉ indices w)
    (β : ℕ → Fin D) :
    sumOver (q :: Q) (wordVal G ι P (push true (.idx q) (push false (.idx q) w))) β =
      ∑ a, G.slash (unitV ι a) * sumOver Q (wordVal G ι P w) β * G.slash (unitV ι a) := by
  rw [sumOver]
  refine sum_congr rfl fun a _ => ?_
  rw [sumOver_idx true hq, sumOver_idx false hq, Function.update_self, sumOver_indep hw, mul_assoc]
  rfl

/-- **Another name for an index that is not summed.** -/
theorem sumOver_rename {p q : ℕ} {Q : List ℕ} (hp : p ∉ Q) (hq : q ∉ Q) (w : List Item)
    (β : ℕ → Fin D) : sumOver Q (wordVal G ι P (w.map (Item.rename p q))) β =
      sumOver Q (wordVal G ι P w) (Function.update β p (β q)) := by
  induction Q generalizing β with
  | nil =>
    rw [sumOver, sumOver, wordVal, wordVal, List.map_map]
    congr 1
    refine List.map_congr_left fun z _ => ?_
    cases z with
    | line v => rfl
    | idx r =>
      rw [Function.comp_apply, Item.rename]
      split_ifs with e
      · rw [e, itemVal, itemVal, Function.update_self]
      · rw [itemVal_idx_update e]
  | cons r Q ih =>
    rw [sumOver, sumOver]
    refine sum_congr rfl fun a _ => ?_
    have h1 : r ≠ p := fun e => hp (e ▸ List.mem_cons_self)
    have h2 : r ≠ q := fun e => hq (e ▸ List.mem_cons_self)
    rw [ih (fun h => hp (List.mem_cons_of_mem _ h)) (fun h => hq (List.mem_cons_of_mem _ h)),
      Function.update_of_ne h2.symm, Function.update_comm h1.symm]

/-- **Another name for an index that is summed.** -/
theorem sumOver_fresh {q f : ℕ} {Q : List ℕ} (hq : q ∉ Q) {w : List Item}
    (hf : f = q ∨ f ∉ Q ∧ f ∉ indices w) (β : ℕ → Fin D) :
    sumOver (f :: Q) (wordVal G ι P (w.map (Item.rename q f))) β =
      sumOver (q :: Q) (wordVal G ι P w) β := by
  rcases hf with rfl | ⟨hf, hw⟩
  · have e : w.map (Item.rename f f) = w := by
      refine (List.map_congr_left fun z _ => ?_).trans w.map_id
      cases z with
      | line v => rfl
      | idx r =>
        rw [Item.rename]
        split_ifs with h
        · rw [h]; rfl
        · rfl
    rw [e]
  · rw [sumOver, sumOver]
    refine sum_congr rfl fun a _ => ?_
    rw [sumOver_rename hq hf, Function.update_self]
    by_cases h : f = q
    · rw [h, Function.update_idem]
    · rw [Function.update_comm h, sumOver_indep hw]

end QED.FourLoop.LineTrace

end
