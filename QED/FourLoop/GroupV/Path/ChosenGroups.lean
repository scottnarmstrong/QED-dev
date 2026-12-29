/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ChosenRows

/-!
# Rows with inserted values: no entry of a group is left out

`ChosenTest.groups`: if the tests that visit only the chosen labels and coefficients hold in all
groups, and the visited entries add up to all entries, then the tests of `InsertionTest` for all
labels and all rows hold in each group.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (rec_eq)

noncomputable section

/-! ### The entries of a label -/

/-- A label has an entry in a group, or one of the other entries does. -/
private theorem occursIn_cons (g id key g' h : ℕ) (s : Bool) (v : ℕ) (t : GroupValues) :
    occursIn g ⟨id, key, .c g' h s v t⟩ =
      if g' = g then true else occursIn g ⟨id, key, t⟩ := by
  by_cases hg : g' = g
  · subst hg
    simp only [occursIn, labelFromGroup, fromGroup, Nat.beq_refl, ite_true]
  · have h1 : Nat.beq g' g = false := Bool.eq_false_iff.2 fun h => hg (Nat.beq_eq ▸ h)
    simp only [occursIn, labelFromGroup, fromGroup, h1, hg, ite_false]

/-- A label without an entry in a group has no value there. -/
private theorem labelFromGroup_of_not_occursIn {g : ℕ} {L : Label} (h : occursIn g L = false) :
    labelFromGroup g L = .z := by
  unfold occursIn at h
  cases h1 : labelFromGroup g L with
  | z => rfl
  | c => rw [h1] at h; exact (Bool.true_eq_false.mp h).elim

/-- The set of the groups of a label. -/
private theorem testBit_labelGroups (g : ℕ) (L : Label) :
    (labelGroups L).testBit g = occursIn g L := by
  obtain ⟨id, key, vs⟩ := L
  induction vs with
  | z => exact Nat.zero_testBit g
  | c g' h s v t ih =>
    rw [occursIn_cons, ← ih]
    change (Nat.lor (2 ^ g') (valueGroups t)).testBit g = _
    rw [show Nat.lor (2 ^ g') (valueGroups t) = 2 ^ g' ||| valueGroups t from rfl,
      Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hg : g' = g
    · simp [hg]
    · simp only [hg, decide_false, Bool.false_or, ite_false]
      rfl

/-- The groups below `G` with an entry are at most as many as the entries. -/
private theorem sum_occursIn_le (G : ℕ) (L : Label) :
    ∑ g ∈ Finset.range G, (if occursIn g L then 1 else 0) ≤ numberOfEntries L := by
  obtain ⟨id, key, vs⟩ := L
  induction vs with
  | z => simp [occursIn, labelFromGroup, fromGroup]
  | c g' h s v t ih =>
    have h1 (g : ℕ) : (if occursIn g ⟨id, key, .c g' h s v t⟩ then 1 else 0) ≤
        (if g' = g then 1 else 0) + if occursIn g ⟨id, key, t⟩ then 1 else 0 := by
      rw [occursIn_cons]
      split_ifs <;> simp_all
    refine (Finset.sum_le_sum fun g _ => h1 g).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    change _ ≤ Nat.succ (numberOfEntries ⟨id, key, t⟩)
    split_ifs <;> omega

/-- The groups of a stored label. -/
private theorem testBit_storedGroupSet (g g' : ℕ) (c : DigitClass) (p n : StoredLanes)
    (l : StoredGroups) : (storedGroupSet (.c g' c p n l)).testBit g =
      (decide (g' = g) || (storedGroupSet l).testBit g) := by
  change (2 ^ g' ||| storedGroupSet l).testBit g = _
  rw [Nat.testBit_or, Nat.testBit_two_pow]

/-- **A label without an entry in a group passes the test there.** -/
private theorem checkStoredInGroup_of_not_occursIn {F : ℕ → Factor} {p : ℕ → PackParams}
    {G g : ℕ} {T : ℕ → ℕ} {s : StoredLabel} (hs : checkStoredShape G T s = true)
    (h : occursIn g s.L = false) : checkStoredInGroup F p g s = true := by
  obtain ⟨L, V, l⟩ := s
  have h1 : storedGroupSet l = labelGroups L := by
    replace hs : lazyAnd (lazyAnd _ (Nat.beq (storedGroupSet l) (labelGroups L))) _ = true := hs
    rw [lazyAnd_eq, lazyAnd_eq, Bool.and_eq_true, Bool.and_eq_true] at hs
    exact Nat.eq_of_beq_eq_true hs.1.2
  have h2 : (storedGroupSet l).testBit g = false := by rw [h1, testBit_labelGroups]; exact h
  clear hs h1
  unfold checkStoredInGroup
  dsimp only
  rw [lazyAnd_eq, Bool.and_eq_true]
  refine ⟨by rw [smallLabelFast, labelFromGroup_of_not_occursIn h], ?_⟩
  clear h
  induction l with
  | z => rfl
  | c g' c q n l ih =>
    rw [testBit_storedGroupSet, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
    have h3 : Nat.beq g' g = false := Bool.eq_false_iff.2 fun h => h2.1 (Nat.beq_eq ▸ h)
    simp only [h3]
    exact ih h2.2

/-! ### Counting -/

/-- Smaller terms with a sum that is not smaller are equal. -/
private theorem eq_of_sum_le {α : Type} {a b : α → ℕ} (hab : ∀ x, a x ≤ b x) {l : List α}
    (h : (l.map b).sum ≤ (l.map a).sum) : ∀ x ∈ l, a x = b x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have h1 : (l.map a).sum ≤ (l.map b).sum := List.sum_le_sum fun x _ => hab x
    have h2 := hab y
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [by omega, ih (by omega) x hx]

/-- A bound for the sum over the groups of each item bounds the sum over the groups of a list. -/
private theorem sum_groups_le {α : Type} (G : ℕ) {f : ℕ → α → ℕ} {e : α → ℕ}
    (h : ∀ a, ∑ g ∈ Finset.range G, f g a ≤ e a) (l : List α) :
    ∑ g ∈ Finset.range G, (l.map (f g)).sum ≤ (l.map e).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    exact Nat.add_le_add (h a) ih

/-- The sum of the first values. -/
private theorem firstSum_eq (N : ℕ → ℕ) (G : ℕ) : firstSum N G = ∑ g ∈ Finset.range G, N g := by
  induction G with
  | zero => rfl
  | succ G ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact Nat.add_comm (N G) (firstSum N G)

/-- A sum over the rows, written with a recursor. -/
private theorem rec_sum (f : ChosenRow → ℕ) (R : List ChosenRow) :
    List.rec (motive := fun _ => ℕ) 0 (fun r _ s => Nat.add (f r) s) R = (R.map f).sum := by
  induction R with
  | nil => rfl
  | cons r R ih => exact congrArg (Nat.add (f r)) ih

/-- `1` for a label with an entry in the group `g`. -/
private def occurs (g : ℕ) (L : Label) : ℕ := if occursIn g L then 1 else 0

/-- A label that passes the test has an entry. -/
private theorem labelPasses_le (F : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (s : StoredLabel) :
    labelPasses F p g s ≤ occurs g s.L := by
  cases h1 : occursIn g s.L <;> cases h2 : checkNamedInGroup F p g s <;>
    simp [labelPasses, occurs, lazyAnd_eq, h1, h2]

/-- **Nothing is left out**: if the visited entries add up to all entries, then in each group every
label with an entry has passed the test, and every coefficient with an entry was visited. -/
private theorem ChosenTest.complete {F : ℕ → Factor} {p : ℕ → PackParams} {G : ℕ}
    {S : List (List StoredLabel)} {rows : List (List InsertedRow)} {tree : ItemTree StoredLabel}
    {choice : ℕ → Choice} {R : List ChosenRow} {N : ℕ → ℕ} (h : ChosenTest G S rows tree R N)
    (hN : ∀ g < G, chosenSum (labelPasses F p g) tree (choice g) + chosenTerms g R = N g)
    {g : ℕ} (hg : g < G) :
    (∀ s ∈ S.flatten, labelPasses F p g s = occurs g s.L) ∧
      ∀ r ∈ R, chosenSum (termOccurs g) r.terms (r.choice g) =
        ((r.terms.toList []).map (termOccurs g)).sum := by
  let P (g : ℕ) : ℕ := (S.flatten.map fun s => occurs g s.L).sum
  let Q (g : ℕ) : ℕ := (R.map fun r => ((r.terms.toList []).map (termOccurs g)).sum).sum
  have hP (g : ℕ) : chosenSum (labelPasses F p g) tree (choice g) ≤
      (S.flatten.map (labelPasses F p g)).sum := h.labels ▸ chosenSum_le _ _ _
  have hP' (g : ℕ) : (S.flatten.map (labelPasses F p g)).sum ≤ P g :=
    List.sum_le_sum fun s _ => labelPasses_le F p g s
  have hQ (g : ℕ) : chosenTerms g R ≤ Q g :=
    (rec_sum _ R).le.trans (List.sum_le_sum fun r _ => chosenSum_le _ _ _)
  have h1 : ∑ g ∈ Finset.range G, (P g + Q g) ≤ ∑ g ∈ Finset.range G, N g := by
    rw [← firstSum_eq N G, Nat.eq_of_beq_eq_true h.count, Finset.sum_add_distrib]
    refine Nat.add_le_add ?_ ?_
    · rw [chosenSum_all, h.labels]
      exact sum_groups_le G (fun s : StoredLabel => sum_occursIn_le G s.L) _
    · refine (sum_groups_le G (fun r => sum_groups_le G (e := fun u => numberOfEntries u.2.1)
        (fun u => ?_) (r.terms.toList [])) R).trans ((rec_sum _ R).trans ?_).ge
      · simp only [termOccurs, rec_eq]
        exact sum_occursIn_le G u.2.1
      · exact congrArg List.sum (List.map_congr_left fun r _ => chosenSum_all _ _)
  have h2 : ∀ g < G, N g ≤ P g + Q g := fun g hg => by
    rw [← hN g hg]
    exact Nat.add_le_add ((hP g).trans (hP' g)) (hQ g)
  have h3 : N g = P g + Q g := by
    by_contra hne
    exact absurd h1 (not_le.2 (Finset.sum_lt_sum (fun i hi => h2 i (Finset.mem_range.1 hi))
      ⟨g, Finset.mem_range.2 hg, lt_of_le_of_ne (h2 g hg) hne⟩))
  have h4 := hN g hg
  have h5 := (hP g).trans (hP' g)
  have h6 := hP' g
  have h7 := hP g
  have h8 := hQ g
  refine ⟨eq_of_sum_le (labelPasses_le F p g) (by change P g ≤ _; omega), ?_⟩
  refine eq_of_sum_le (fun r => chosenSum_le _ _ _) ?_
  rw [← rec_sum fun r => chosenSum (termOccurs g) r.terms (r.choice g)]
  change Q g ≤ chosenTerms g R
  omega

/-! ### The tests in the groups -/

/-- A test for all entries of a list of lists. -/
private theorem every_of_forall {α : Type} {f : α → Bool} : ∀ {l : List (List α)},
    (∀ x ∈ l.flatten, f x = true) → every f l = true
  | [], _ => rfl
  | r :: l, h => by
    have h1 : ∀ r : List α, (∀ x ∈ r, f x = true) →
        List.rec (motive := fun _ => Bool) true (fun x _ t => lazyAnd (f x) t) r = true := by
      intro r hr
      induction r with
      | nil => rfl
      | cons a r ih =>
        exact lazyAnd_of (hr a List.mem_cons_self) (ih fun x hx => hr x (List.mem_cons_of_mem a hx))
    rw [List.flatten_cons] at h
    exact lazyAnd_of (h1 r fun x hx => h x (List.mem_append_left _ hx))
      (every_of_forall fun x hx => h x (List.mem_append_right _ hx))

/-- The test of a list of rows holds for each row. -/
private theorem rec_of_mem {f : ChosenRow → Bool} {R : List ChosenRow}
    (h : List.rec (motive := fun _ => Bool) true (fun r _ s => lazyAnd (f r) s) R = true) :
    ∀ r ∈ R, f r = true := by
  induction R with
  | nil => simp
  | cons a R ih =>
    replace h : lazyAnd (f a) (List.rec true (fun r _ s => lazyAnd (f r) s) R) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    exacts [h.1, ih h.2 r hr]

/-- **The tests of all labels and all rows in each group**, from those that visit only the chosen
labels and coefficients: the entries that they have visited add up to all entries. -/
theorem ChosenTest.groups {F F₂ : ℕ → Factor} {p : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ}
    {S : List (List StoredLabel)} {rows : List (List InsertedRow)} {tree : ItemTree StoredLabel}
    {choice : ℕ → Choice} {R : List ChosenRow} {N : ℕ → ℕ} (h : ChosenTest G S rows tree R N)
    (hS : every (checkStoredShape G T) S = true)
    (hg : ∀ g < G, chosenInGroup F F₂ p tree choice R N g = true) :
    ∀ g < G, lazyAnd (every (checkStoredInGroup F p g) S)
      (every (checkInsertedRow F F₂ p g) rows) = true := by
  have h1 (g) (hgG : g < G) := by
    have h2 := hg g hgG
    rw [chosenInGroup, lazyAnd_eq, Bool.and_eq_true] at h2
    exact h2
  intro g hgG
  obtain ⟨h2, h3⟩ := h.complete (fun g hg => Nat.eq_of_beq_eq_true (h1 g hg).1) hgG
  refine lazyAnd_of (every_of_forall fun s hs => ?_) (every_of_forall fun W hW => ?_)
  · cases h4 : occursIn g s.L with
    | false => exact checkStoredInGroup_of_not_occursIn (every_of_mem hS s hs) h4
    | true =>
      have h5 := h2 s hs
      cases h6 : checkNamedInGroup F p g s with
      | false => simp [labelPasses, occurs, lazyAnd_eq, h4, h6] at h5
      | true => exact h6
  · rw [← h.rows] at hW
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hW
    have h4 := rec_of_mem (h1 g hgG).2 r hr
    rw [lazyAnd_eq, Bool.and_eq_true] at h4
    have h5 := List.map_inj_left.1 h.terms r hr
    exact lazyAnd_of h4.1 (insertionHolds_of_chosen h5 (h5 ▸ h3 r hr) h4.2)

end

end QED.FourLoop.GroupV.Path

end
