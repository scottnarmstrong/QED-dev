/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Normalize

/-!
# Collection by binary key buckets

A bounded binary trie routes terms by bits of their numeric keys.
The leaves compare the full keys, so collisions in the bit code
have no effect on a specialized sum.
-/

public section

namespace QED.ThreeLoopD

/-- A finite trie with weighted lists at depth zero. -/
inductive I5C2TermTrie (α : Type) : ℕ → Type
  | empty {d : ℕ} : I5C2TermTrie α d
  | leaf : List (ℚ × α) → I5C2TermTrie α 0
  | node {d : ℕ} : I5C2TermTrie α d → I5C2TermTrie α d → I5C2TermTrie α (d + 1)

namespace I5C2TermTrie

/-- Add one entry to a leaf, coalescing its equal key if present. -/
@[expose] def addLeaf {α : Type} [DecidableEq α] (p : ℚ × α) :
    List (ℚ × α) → List (ℚ × α)
  | [] => i5C2CollectHead p []
  | q :: L =>
    if p.2 = q.2 then i5C2CollectHead p (q :: L) else q :: addLeaf p L

/-- Insert an item at the path specified by the low bits of its code. -/
@[expose] def insert {α : Type} [DecidableEq α] (p : ℚ × α) :
    (d k : ℕ) → I5C2TermTrie α d → I5C2TermTrie α d
  | 0, _, .empty => .leaf (addLeaf p [])
  | 0, _, .leaf L => .leaf (addLeaf p L)
  | d + 1, k, .empty =>
    if k % 2 = 0 then .node (insert p d (k / 2) .empty) .empty
    else .node .empty (insert p d (k / 2) .empty)
  | d + 1, k, .node L R =>
    if k % 2 = 0 then .node (insert p d (k / 2) L) R else .node L (insert p d (k / 2) R)

/-- List of the retained entries, visiting the zero-bit child first. -/
@[expose] def toList {α : Type} {d : ℕ} : I5C2TermTrie α d → List (ℚ × α)
  | .empty => []
  | .leaf L => L
  | .node L R => L.toList ++ R.toList

private theorem evalSum_addLeaf {α : Type} [DecidableEq α] (F : α → ℂ)
    (p : ℚ × α) (L : List (ℚ × α)) :
    i5C2EvalSum F (addLeaf p L) = (p.1 : ℂ) * F p.2 + i5C2EvalSum F L := by
  induction L with
  | nil =>
    simp only [addLeaf, i5C2CollectHead]
    split <;> simp_all [i5C2EvalSum]
  | cons q L ih =>
    simp only [addLeaf]
    split
    · rename_i h
      rw [i5C2CollectHead, ite_eq_left h]
      by_cases hz : p.1 + q.1 = 0
      · have he := congrArg (fun c : ℚ => (c : ℂ)) hz
        push_cast at he
        simp only [ite_eq_left hz, i5C2EvalSum, List.map_cons, List.sum_cons, ← h]
        rw [← add_assoc, ← add_mul, he, zero_mul, zero_add]
      · simp only [ite_eq_right hz, i5C2EvalSum, List.map_cons, List.sum_cons,
          Rat.cast_add, ← h, add_mul, add_assoc]
    · change (q.1 : ℂ) * F q.2 + i5C2EvalSum F (addLeaf p L) =
        (p.1 : ℂ) * F p.2 + ((q.1 : ℂ) * F q.2 + i5C2EvalSum F L)
      rw [ih]
      abel

theorem evalSum_insert {α : Type} [DecidableEq α] (F : α → ℂ) (p : ℚ × α)
    (d k : ℕ) (T : I5C2TermTrie α d) :
    i5C2EvalSum F (insert p d k T).toList = (p.1 : ℂ) * F p.2 + i5C2EvalSum F T.toList := by
  induction d generalizing k with
  | zero =>
    cases T <;> exact evalSum_addLeaf F p _
  | succ d ih =>
    cases T with
    | empty =>
      simp only [insert]
      split
      · simp only [toList, List.append_nil]
        exact ih (k / 2) .empty
      · simp only [toList, List.nil_append]
        exact ih (k / 2) .empty
    | node L R =>
      simp only [insert]
      split <;> simp only [toList, i5C2_evalSum_append, ih]
      · rw [add_assoc]
      · abel

theorem evalSum_foldl_insert {α : Type} [DecidableEq α] (F : α → ℂ)
    (d : ℕ) (key : α → ℕ) (T : I5C2TermTrie α d) (L : List (ℚ × α)) :
    i5C2EvalSum F (L.foldl (fun t p => insert p d (key p.2) t) T).toList =
      i5C2EvalSum F T.toList + i5C2EvalSum F L := by
  induction L generalizing T with
  | nil => simp [i5C2EvalSum]
  | cons p L ih =>
    rw [List.foldl_cons, ih, evalSum_insert]
    change (p.1 : ℂ) * F p.2 + i5C2EvalSum F T.toList + i5C2EvalSum F L =
      i5C2EvalSum F T.toList + ((p.1 : ℂ) * F p.2 + i5C2EvalSum F L)
    abel

end I5C2TermTrie

/-- Collect weighted terms by routing them through a bounded trie. -/
@[expose] def i5C2NormalizeTrie {α : Type} [DecidableEq α] (depth : ℕ) (key : α → ℕ)
    (L : List (ℚ × α)) : List (ℚ × α) :=
  (L.foldl (fun t p => I5C2TermTrie.insert p depth (key p.2) t) .empty).toList

theorem i5C2_evalSum_normalizeTrie {α : Type} [DecidableEq α]
    (F : α → ℂ) (depth : ℕ) (key : α → ℕ) (L : List (ℚ × α)) :
    i5C2EvalSum F (i5C2NormalizeTrie depth key L) = i5C2EvalSum F L := by
  rw [i5C2NormalizeTrie, I5C2TermTrie.evalSum_foldl_insert]
  simp [I5C2TermTrie.toList, i5C2EvalSum]

end QED.ThreeLoopD
