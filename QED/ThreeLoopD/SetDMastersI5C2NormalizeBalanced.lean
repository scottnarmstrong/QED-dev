/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2NormalizeTrie

/-!
# Balanced collection of rational weights

A balanced consumer combines two consecutive chunks as tries.
Within a trie, merge follows the bit branches and collects equal
keys at the leaves.
-/

public section

namespace QED.ThreeLoopD.I5C2TermTrie

/-- Merge two tries of the same depth. -/
@[expose] def merge {α : Type} [DecidableEq α] :
    (d : ℕ) → I5C2TermTrie α d → I5C2TermTrie α d → I5C2TermTrie α d
  | _, .empty, R => R
  | _, L, .empty => L
  | 0, .leaf L, .leaf R => .leaf (R.foldl (fun u p => addLeaf p u) L)
  | d + 1, .node L₀ L₁, .node R₀ R₁ => .node (merge d L₀ R₀) (merge d L₁ R₁)

private theorem evalSum_foldl_addLeaf {α : Type} [DecidableEq α] (F : α → ℂ)
    (L M : List (ℚ × α)) :
    i5C2EvalSum F (M.foldl (fun u p => addLeaf p u) L) =
      i5C2EvalSum F L + i5C2EvalSum F M := by
  induction M generalizing L with
  | nil => simp [i5C2EvalSum]
  | cons p M ih =>
    rw [List.foldl_cons, ih]
    have h := evalSum_insert F p 0 0 (.leaf L)
    change i5C2EvalSum F (addLeaf p L) = (p.1 : ℂ) * F p.2 + i5C2EvalSum F L at h
    rw [h]
    change (p.1 : ℂ) * F p.2 + i5C2EvalSum F L + i5C2EvalSum F M =
      i5C2EvalSum F L + ((p.1 : ℂ) * F p.2 + i5C2EvalSum F M)
    abel

theorem evalSum_merge {α : Type} [DecidableEq α] (F : α → ℂ)
    (d : ℕ) (L R : I5C2TermTrie α d) :
    i5C2EvalSum F (merge d L R).toList = i5C2EvalSum F L.toList + i5C2EvalSum F R.toList := by
  induction d with
  | zero =>
    cases L <;> cases R
    all_goals first
      | exact evalSum_foldl_addLeaf F _ _
      | simp [merge, toList, i5C2EvalSum]
  | succ d ih =>
    cases L <;> cases R
    · simp [merge, toList, i5C2EvalSum]
    · simp [merge, toList, i5C2EvalSum]
    · simp [merge, toList, i5C2EvalSum]
    · simp only [merge, toList, i5C2_evalSum_append, ih]
      abel

/-- Collect at most (2^n) terms, returning any remaining suffix. -/
@[expose] def consume {α : Type} [DecidableEq α] (d : ℕ) (key : α → ℕ) :
    ℕ → List (ℚ × α) → I5C2TermTrie α d × List (ℚ × α)
  | _, [] => (.empty, [])
  | 0, p :: L => (insert p d (key p.2) .empty, L)
  | n + 1, p :: L =>
    let P := consume d key n (p :: L)
    let Q := consume d key n P.2
    (merge d P.1 Q.1, Q.2)

theorem evalSum_consume {α : Type} [DecidableEq α] (F : α → ℂ)
    (d : ℕ) (key : α → ℕ) (n : ℕ) (L : List (ℚ × α)) :
    i5C2EvalSum F (consume d key n L).1.toList + i5C2EvalSum F (consume d key n L).2 =
      i5C2EvalSum F L := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp [consume, toList, i5C2EvalSum]
    | cons p L =>
      simp only [consume, evalSum_insert, toList]
      simp [i5C2EvalSum]
  | succ n ih =>
    cases L with
    | nil => simp [consume, toList, i5C2EvalSum]
    | cons p L =>
      let P := consume d key n (p :: L)
      let Q := consume d key n P.2
      change i5C2EvalSum F (merge d P.1 Q.1).toList + i5C2EvalSum F Q.2 =
        i5C2EvalSum F (p :: L)
      have hQ : i5C2EvalSum F Q.1.toList + i5C2EvalSum F Q.2 = i5C2EvalSum F P.2 := ih P.2
      rw [evalSum_merge, add_assoc, hQ]
      exact ih (p :: L)

end QED.ThreeLoopD.I5C2TermTrie

namespace QED.ThreeLoopD

/-- Normalize a bounded prefix by balanced collection, retaining any suffix. -/
@[expose] def i5C2NormalizeBalanced {α : Type} [DecidableEq α] (d n : ℕ)
    (key : α → ℕ) (L : List (ℚ × α)) : List (ℚ × α) :=
  let P := I5C2TermTrie.consume d key n L
  P.1.toList ++ P.2

theorem i5C2_evalSum_normalizeBalanced {α : Type} [DecidableEq α]
    (F : α → ℂ) (d n : ℕ) (key : α → ℕ) (L : List (ℚ × α)) :
    i5C2EvalSum F (i5C2NormalizeBalanced d n key L) = i5C2EvalSum F L := by
  rw [i5C2NormalizeBalanced, i5C2_evalSum_append, I5C2TermTrie.evalSum_consume]

end QED.ThreeLoopD
