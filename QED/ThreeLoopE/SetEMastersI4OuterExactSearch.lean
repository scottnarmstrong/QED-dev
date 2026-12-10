/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactLookup

/-!
# Set (e), master I₄: indexed rational argument search

A binary tree of sample values selects a short list of candidate
rational representatives. The search result is justified by the
exact equality test on that list.
-/

@[expose] public section

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Binary search tree for the rational samples, with a list for collisions. -/
inductive I4ExactSearchTree (α : Type*)
  | empty
  | node (key : ℚ) (values : List (I4ExactRational × α))
      (left right : I4ExactSearchTree α)

/-- Select a collision list by sample comparisons. -/
def I4ExactSearchTree.bucket (key : ℚ) : I4ExactSearchTree α → List (I4ExactRational × α)
  | .empty => []
  | .node pivot u l r =>
    if key < pivot then l.bucket key
    else if pivot < key then r.bucket key else u

/-- Verify a rational identity against the candidates at the selected sample. -/
def i4ExactBucketLookup (r : I4ExactRational) : List (I4ExactRational × α) → Option α
  | [] => none
  | q :: u => if r.denominatorTest && q.1.denominatorTest && r.equalTest q.1
    then some q.2 else i4ExactBucketLookup r u

theorem i4_exact_bucket_lookup_sound {y : ℝ} (hy : 0 < y)
    {r : I4ExactRational} {u : List (I4ExactRational × α)} {a : α}
    (h : i4ExactBucketLookup r u = some a) :
    ∃ q, (q, a) ∈ u ∧ r.value y = q.value y := by
  induction u with
  | nil => simp [i4ExactBucketLookup] at h
  | cons p u ih =>
    unfold i4ExactBucketLookup at h
    split at h
    next ht =>
      rw [← Option.some.inj h]
      simp only [Bool.and_eq_true] at ht
      exact ⟨p.1, by simp, i4_exact_rational_value_eq hy ht.1.1 ht.1.2 ht.2⟩
    next =>
      obtain ⟨q, hq, hv⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hv⟩

/-- All entries are inherited from the candidate lists of the search tree. -/
def I4ExactSearchTree.entries : I4ExactSearchTree α → List (I4ExactRational × α)
  | .empty => []
  | .node _ u l r => u ++ l.entries ++ r.entries

theorem i4_exact_search_bucket_subset (t : I4ExactSearchTree α) (s : ℚ)
    (q : I4ExactRational × α) (h : q ∈ t.bucket s) : q ∈ t.entries := by
  induction t with
  | empty => simp [I4ExactSearchTree.bucket] at h
  | node p u l r ihL ihR =>
    unfold I4ExactSearchTree.bucket at h
    split at h
    · exact List.mem_append_left _ (List.mem_append_right _ (ihL h))
    · split at h
      · exact List.mem_append_right _ (ihR h)
      · exact List.mem_append_left _ (List.mem_append_left _ h)

/-- Search by sample, then verify the exact identity. -/
def I4ExactSearchTree.lookup (t : I4ExactSearchTree α) (r : I4ExactRational) : Option α :=
  i4ExactBucketLookup r (t.bucket r.sample)

theorem i4_exact_search_tree_lookup_sound {y : ℝ} (hy : 0 < y)
    {t : I4ExactSearchTree α} {r : I4ExactRational} {a : α}
    (h : t.lookup r = some a) : ∃ q, (q, a) ∈ t.entries ∧ r.value y = q.value y := by
  obtain ⟨q, hq, hv⟩ := i4_exact_bucket_lookup_sound hy h
  exact ⟨q, i4_exact_search_bucket_subset t r.sample _ hq, hv⟩

end QED.ThreeLoopE

end
