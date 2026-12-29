/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.ReplaySound

/-!
# The relation test, one group of columns at a time

The test of a relation is split into a part without large numbers (`checkRelationShape`) and one
part for each group of columns (`checkRelationInGroup`), so that each group can have a declaration
of its own.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

/-- The recursor of `Bool` as an `if`. -/
theorem bool_rec_eq (a b c : Bool) : Bool.rec (motive := fun _ => Bool) a b c = if c = true then b
    else a := by
  cases c <;> rfl

/-- `isListedGroup` in terms of the set of the listed groups. -/
theorem isListedGroup_eq {g : ℕ} : ∀ l : GroupList, isListedGroup g l = (listedGroups l).testBit g
  | .z => by simp [isListedGroup, listedGroups]
  | .c g' l => by
    have h1 : isListedGroup g (.c g' l) = Bool.rec (isListedGroup g l) true (Nat.beq g' g) := rfl
    have h2 : listedGroups (.c g' l) = 2 ^ g' ||| listedGroups l := rfl
    rw [h1, h2, Nat.testBit_or, Nat.testBit_two_pow, bool_rec_eq, isListedGroup_eq l]
    by_cases h : g' = g
    · simp [h]
    · simp [h]

/-- Values that are small in each group are small. -/
theorem smallValues_of {P : ℕ → PackParams} : ∀ {l : GroupValues}, (∀ g, (valueGroups l).testBit g =
    true → smallInGroup (P g) g l = true) →
    smallValues P l = true
  | .z, _ => rfl
  | .c g h s v l, H => by
    have h1 : smallValues P (.c g h s v l) = lazyAnd (smallNumber (P g) h v) (smallValues P l) :=
        rfl
    have h2 (k) : (valueGroups (.c g h s v l)).testBit k = (decide (g = k) || (valueGroups
        l).testBit k) := by
      have : valueGroups (.c g h s v l) = 2 ^ g ||| valueGroups l := rfl
      rw [this, Nat.testBit_or, Nat.testBit_two_pow]
    have h3 (k) : smallInGroup (P k) k (.c g h s v l) =
        Bool.rec (smallInGroup (P k) k l) (lazyAnd (smallNumber (P k) h v) (smallInGroup (P k) k l))
            (Nat.beq g k) := rfl
    rw [h1, lazyAnd_eq, Bool.and_eq_true]
    constructor
    · have h4 := H g (by simp [h2])
      rw [h3, bool_rec_eq, ite_eq_left (by simp), lazyAnd_eq, Bool.and_eq_true] at h4
      exact h4.1
    · refine smallValues_of fun k hk => ?_
      have h4 := H k (by simp [h2, hk])
      rw [h3, bool_rec_eq] at h4
      split_ifs at h4
      · rw [lazyAnd_eq, Bool.and_eq_true] at h4
        exact h4.2
      · exact h4

/-- The two parts of the test of the terms together. -/
theorem termsAdmissible_of {dz de : ℕ} {P : ℕ → PackParams} : ∀ {l : ShortTerms}, shortDegreesLe dz
    de l = true →
    (∀ g, (termGroups l).testBit g = true → smallTermsInGroup (P g) g l = true) → termsAdmissible dz
        de P l = true
  | .z, _, _ => rfl
  | .o L l, h, H => by
    have h1 : termsAdmissible dz de P (.o L l) = lazyAnd (smallLabel P L) (termsAdmissible dz de P
        l) := rfl
    have h2 (k) : (termGroups (.o L l)).testBit k = ((valueGroups L.vs).testBit k || (termGroups
        l).testBit k) :=
      Nat.testBit_or ..
    have h3 (k) (hk : (termGroups (.o L l)).testBit k = true) : smallLabelInGroup (P k) k L = true ∧
        smallTermsInGroup (P k) k l = true := by
      have h4 : lazyAnd (smallLabelInGroup (P k) k L) (smallTermsInGroup (P k) k l) = true := H k hk
      simpa only [lazyAnd_eq, Bool.and_eq_true] using h4
    rw [h1, lazyAnd_eq, Bool.and_eq_true]
    exact ⟨smallValues_of fun k hk => (h3 k (by simp [h2, hk])).1,
      termsAdmissible_of h fun k hk => (h3 k (by simp [h2, hk])).2⟩
  | .c m L l, h, H => by
    have h1 : termsAdmissible dz de P (.c m L l) = lazyAnd (degreesLe m dz de)
        (lazyAnd (smallLabel P L) (termsAdmissible dz de P l)) := rfl
    have h2 (k) : (termGroups (.c m L l)).testBit k = ((valueGroups L.vs).testBit k || (termGroups
        l).testBit k) :=
      Nat.testBit_or ..
    have h3 (k) (hk : (termGroups (.c m L l)).testBit k = true) : smallLabelInGroup (P k) k L = true
        ∧
        smallTermsInGroup (P k) k l = true := by
      have h4 : lazyAnd (smallLabelInGroup (P k) k L) (smallTermsInGroup (P k) k l) = true := H k hk
      simpa only [lazyAnd_eq, Bool.and_eq_true] using h4
    have h5 : lazyAnd (degreesLe m dz de) (shortDegreesLe dz de l) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h5
    rw [h1, lazyAnd_eq, lazyAnd_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨h5.1, smallValues_of fun k hk => (h3 k (by simp [h2, hk])).1,
      termsAdmissible_of h5.2 fun k hk => (h3 k (by simp [h2, hk])).2⟩

/-- The tests of the groups together. -/
theorem holdsInGroups_of {dz de : ℕ} {P : ℕ → PackParams} {G N : ℕ} {p n : ShortTerms} :
    ∀ {l : GroupList}, groupsAdmissible dz de P G N l = true →
    (∀ g, (listedGroups l).testBit g = true → relationSide (P g) p n g = relationSide (P g) n p g) →
        holdsInGroups dz de P N p n l = true
  | .z, _, _ => rfl
  | .c g l, h, H => by
    have h1 : lazyAnd (lazyAnd (Nat.ble (Nat.succ g) G) (lazyAnd (paramsAdmissible dz de (P g))
        (Nat.ble N (P g).nr)))
      (groupsAdmissible dz de P G N l) = true := h
    have h2 : holdsInGroups dz de P N p n (.c g l) = lazyAnd (lazyAnd (paramsAdmissible dz de (P g))
        (lazyAnd (Nat.ble N (P g).nr)
      (Nat.beq (relationSide (P g) p n g) (relationSide (P g) n p g)))) (holdsInGroups dz de P N p n
          l) := rfl
    have h3 (k) : (listedGroups (.c g l)).testBit k = (decide (g = k) || (listedGroups l).testBit
        k) := by
      have : listedGroups (.c g l) = 2 ^ g ||| listedGroups l := rfl
      rw [this, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1
    simp only [h2, lazyAnd_eq, Bool.and_eq_true]
    exact ⟨⟨h1.1.2.1, h1.1.2.2, by rw [H g (by simp [h3])]; exact Nat.beq_refl _⟩,
      holdsInGroups_of h1.2 fun k hk => H k (by simp [h3, hk])⟩

/-- The listed groups are below `G`. -/
theorem groupsAdmissible_lt {dz de : ℕ} {P : ℕ → PackParams} {G N g : ℕ} : ∀ {l : GroupList},
    groupsAdmissible dz de P G N l = true →
    (listedGroups l).testBit g = true → g < G
  | .z, _, h => by simp [listedGroups] at h
  | .c g' l, h, hg => by
    have h1 : lazyAnd (lazyAnd (Nat.ble (Nat.succ g') G) (lazyAnd (paramsAdmissible dz de (P g'))
        (Nat.ble N (P g').nr)))
      (groupsAdmissible dz de P G N l) = true := h
    have h3 : listedGroups (.c g' l) = 2 ^ g' ||| listedGroups l := rfl
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1
    rw [h3, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · obtain rfl : g' = g := by simpa using hg
      exact Nat.le_of_ble_eq_true h1.1.1
    · exact groupsAdmissible_lt h1.2 hg

/-- **The parts together give the whole test.** -/
theorem checkRelation_of_split {dz de : ℕ} {P : ℕ → PackParams} {G : ℕ} {r : Relation}
    (h : checkRelationShape dz de P G r = true)
    (H : ∀ g < G, checkRelationInGroup P g r = true) : checkRelation dz de P r = true := by
  have h1 : lazyAnd (shortDegreesLe dz de r.p) (lazyAnd (shortDegreesLe dz de r.n)
      (lazyAnd (Nat.beq (Nat.lor (Nat.lor (termGroups r.p) (termGroups r.n))
    (listedGroups r.g)) (listedGroups r.g)) (groupsAdmissible dz de P G (Nat.add (termNorm r.p)
        (termNorm r.n)) r.g))) = true := h
  simp only [lazyAnd_eq, Bool.and_eq_true] at h1
  obtain ⟨h2, h3, h4, h5⟩ := h1
  have h6 : (termGroups r.p ||| termGroups r.n) ||| listedGroups r.g = listedGroups r.g :=
      Nat.eq_of_beq_eq_true h4
  have h7 (g) (hg : (listedGroups r.g).testBit g = true) : smallTermsInGroup (P g) g r.p = true ∧
      smallTermsInGroup (P g) g r.n = true ∧
      relationSide (P g) r.p r.n g = relationSide (P g) r.n r.p g := by
    have h8 : Bool.rec (motive := fun _ => Bool) true (lazyAnd (smallTermsInGroup (P g) g r.p)
        (lazyAnd (smallTermsInGroup (P g) g r.n)
      (Nat.beq (relationSide (P g) r.p r.n g) (relationSide (P g) r.n r.p g)))) (isListedGroup g
          r.g) = true := H g (groupsAdmissible_lt h5 hg)
    rw [bool_rec_eq, isListedGroup_eq, hg, ite_eq_left rfl] at h8
    simp only [lazyAnd_eq, Bool.and_eq_true] at h8
    exact ⟨h8.1, h8.2.1, Nat.eq_of_beq_eq_true h8.2.2⟩
  have h9 (g) (hg : (termGroups r.p).testBit g = true ∨ (termGroups r.n).testBit g = true) :
      (listedGroups r.g).testBit g = true := by
    have := congrArg (fun a => a.testBit g) h6
    simp only [Nat.testBit_or] at this
    rw [← this]
    rcases hg with hg | hg <;> simp [hg]
  have h10 : checkRelation dz de P r = lazyAnd (termsAdmissible dz de P r.p)
      (lazyAnd (termsAdmissible dz de P r.n) (lazyAnd (Nat.beq (Nat.lor
    (Nat.lor (termGroups r.p) (termGroups r.n)) (listedGroups r.g)) (listedGroups r.g))
      (holdsInGroups dz de P (Nat.add (termNorm r.p) (termNorm r.n)) r.p r.n r.g))) := rfl
  simp only [h10, lazyAnd_eq, Bool.and_eq_true]
  exact ⟨termsAdmissible_of h2 fun g hg => (h7 g (h9 g (.inl hg))).1, termsAdmissible_of h3 fun g
      hg => (h7 g (h9 g (.inr hg))).2.1,
    h4, holdsInGroups_of h5 fun g hg => (h7 g hg).2.2⟩

end QED.Algebra.RatCert.Replay

end
