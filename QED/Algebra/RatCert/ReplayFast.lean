/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.ReplaySplit
public import QED.Algebra.RatCert.StoredFast

/-!
# The relation test with one look-up for each label

`checkRelationFast` is the test of a relation in a group of columns that looks up each label once.
Together with the test that the groups of each label increase (`relationSorted`) it implies
`checkRelationInGroup`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

/-! ### Both forms of the test agree -/

/-- The look-up gives the same value. -/
theorem withGroupValueFast_eq (L : Label) (g : ℕ) (b : Bool) (f : ℕ → ℕ) (r : ℕ) :
    withGroupValueFast L g b f r = withGroupValue L g b f r := by
  obtain ⟨id, key, vs⟩ := L
  induction vs with
  | z => rfl
  | c g' h s v l ih =>
    have h1 : withGroupValue ⟨id, key, .c g' h s v l⟩ g b f r =
        Bool.rec (withGroupValue ⟨id, key, l⟩ g b f r) (Bool.rec r (f v) (sameSign s b)) (Nat.beq g'
            g) := rfl
    have h2 : withGroupValueFast ⟨id, key, .c g' h s v l⟩ g b f r = GroupValues.rec r (fun _ _ s v _
        _ => Bool.rec r (f v) (sameSign s b))
        (Bool.rec (motive := fun _ => GroupValues) (fromGroup g l) (.c g' h s v l) (Nat.beq g'
            g)) := rfl
    rw [h1, h2, ← ih]
    cases Nat.beq g' g <;> rfl

/-- The sum with one look-up for each label is the sum. -/
theorem termSumFast_eq (P : PackParams) (g : ℕ) (b : Bool) : ∀ l : ShortTerms, termSumFast P l g b =
    termSum P l g b
  | .z => rfl
  | .o L l => by
    have h1 : termSumFast P (.o L l) g b = withGroupValueFast L g b (fun v =>
        Nat.add v (termSumFast P l g b)) (termSumFast P l g b) := rfl
    have h2 : termSum P (.o L l) g b = withGroupValue L g b (fun v => Nat.add v (termSum P l g b))
        (termSum P l g b) := rfl
    rw [h1, h2, withGroupValueFast_eq, termSumFast_eq P g b l]
  | .c k L l => by
    have h1 : termSumFast P (.c k L l) g b =
      withGroupValueFast L g b (fun v => Nat.add (Nat.mul (shortPolyNumber P k) v) (termSumFast P l
          g b)) (termSumFast P l g b) := rfl
    have h2 : termSum P (.c k L l) g b =
      withGroupValue L g b (fun v => Nat.add (Nat.mul (shortPolyNumber P k) v) (termSum P l g b))
          (termSum P l g b) := rfl
    rw [h1, h2, withGroupValueFast_eq, termSumFast_eq P g b l]

/-- If the groups from `lo` on increase, then a smaller group has no entry. -/
theorem smallInGroup_of_sorted {P : PackParams} {g : ℕ} : ∀ {l : GroupValues} {lo : ℕ},
    groupsSorted l lo = true → g < lo → smallInGroup P g l = true
  | .z, _, _, _ => rfl
  | .c g' h s v l, lo, h1, h2 => by
    have h3 : lazyAnd (Nat.ble lo g') (groupsSorted l (g' + 1)) = true := h1
    rw [lazyAnd_eq, Bool.and_eq_true] at h3
    have h4 := Nat.le_of_ble_eq_true h3.1
    have h5 : smallInGroup P g (.c g' h s v l) =
        Bool.rec (smallInGroup P g l) (lazyAnd (smallNumber P h v) (smallInGroup P g l)) (Nat.beq g'
            g) := rfl
    rw [h5, bool_rec_eq, ite_eq_right (by simp; omega)]
    exact smallInGroup_of_sorted h3.2 (by omega)

/-- If the groups of a label increase, it is enough to test the first entry for a group. -/
theorem smallLabelInGroup_of_fast {P : PackParams} {g : ℕ} {L : Label} (h : smallLabelFast P g L =
    true) (hi : labelSorted L = true) : smallLabelInGroup P g L = true := by
  obtain ⟨id, key, vs⟩ := L
  have key : ∀ (l : GroupValues) (lo : ℕ), groupsSorted l lo = true → GroupValues.rec (motive :=
      fun _ => Bool) true
      (fun _ h _ v _ _ => smallNumber P h v) (fromGroup g l) = true → smallInGroup P g l = true :=
          by
    intro l
    induction l with
    | z => intros; rfl
    | c g' k s v l ih =>
      intro lo h1 h2
      have h3 : lazyAnd (Nat.ble lo g') (groupsSorted l (g' + 1)) = true := h1
      rw [lazyAnd_eq, Bool.and_eq_true] at h3
      have h5 : smallInGroup P g (.c g' k s v l) =
        Bool.rec (smallInGroup P g l) (lazyAnd (smallNumber P k v) (smallInGroup P g l)) (Nat.beq g'
            g) := rfl
      have h6 : fromGroup g (.c g' k s v l) = Bool.rec (motive := fun _ => GroupValues) (fromGroup g
          l) (.c g' k s v l) (Nat.beq g' g) := rfl
      rw [h6] at h2
      rw [h5]
      rcases hb : Nat.beq g' g with _ | _
      · rw [hb] at h2
        exact ih _ h3.2 h2
      · rw [hb] at h2
        have h7 := Nat.eq_of_beq_eq_true hb
        change lazyAnd (smallNumber P k v) (smallInGroup P g l) = true
        rw [lazyAnd_eq, Bool.and_eq_true]
        exact ⟨h2, smallInGroup_of_sorted h3.2 (by omega)⟩
  exact key vs 0 hi h

/-- The test of the first entries is enough if the groups of each label increase. -/
theorem smallTermsInGroup_of_fast {P : PackParams} {g : ℕ} : ∀ {l : ShortTerms}, smallTermsFast P g
    l = true → termsSorted l = true → smallTermsInGroup P g l = true
  | .z, _, _ => rfl
  | .o L l, h, hi => by
    have h1 : lazyAnd (smallLabelFast P g L) (smallTermsFast P g l) = true := h
    have h2 : lazyAnd (labelSorted L) (termsSorted l) = true := hi
    change lazyAnd (smallLabelInGroup P g L) (smallTermsInGroup P g l) = true
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨smallLabelInGroup_of_fast h1.1 h2.1, smallTermsInGroup_of_fast h1.2 h2.2⟩
  | .c k L l, h, hi => by
    have h1 : lazyAnd (smallLabelFast P g L) (smallTermsFast P g l) = true := h
    have h2 : lazyAnd (labelSorted L) (termsSorted l) = true := hi
    change lazyAnd (smallLabelInGroup P g L) (smallTermsInGroup P g l) = true
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨smallLabelInGroup_of_fast h1.1 h2.1, smallTermsInGroup_of_fast h1.2 h2.2⟩

/-- **The test with one look-up for each label implies the test of the group.** -/
theorem checkRelationInGroup_of_fast {P : ℕ → PackParams} {g : ℕ} {r : Relation}
    (hi : relationSorted r = true) (h : checkRelationFast P g r = true) : checkRelationInGroup P g r
    = true := by
  obtain ⟨p, n, l⟩ := r
  have h1 : Bool.rec (motive := fun _ => Bool) true (lazyAnd (smallTermsFast (P g) g p)
      (lazyAnd (smallTermsFast (P g) g n)
    (Nat.beq (relationSideFast (P g) p n g) (relationSideFast (P g) n p g)))) (isListedGroup g l) =
        true := h
  have h2 : lazyAnd (termsSorted p) (termsSorted n) = true := hi
  have h3 (a b : ShortTerms) : relationSideFast (P g) a b g = relationSide (P g) a b g :=
    congrArg₂ Nat.add (termSumFast_eq _ _ _ a) (termSumFast_eq _ _ _ b)
  change Bool.rec (motive := fun _ => Bool) true (lazyAnd (smallTermsInGroup (P g) g p)
      (lazyAnd (smallTermsInGroup (P g) g n)
    (Nat.beq (relationSide (P g) p n g) (relationSide (P g) n p g)))) (isListedGroup g l) = true
  rw [bool_rec_eq] at h1 ⊢
  split_ifs at h1 ⊢ with h4
  · simp only [h3, lazyAnd_eq, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨smallTermsInGroup_of_fast h1.1 h2.1, smallTermsInGroup_of_fast h1.2.1 h2.2, h1.2.2⟩
  · rfl

end QED.Algebra.RatCert.Replay

end
