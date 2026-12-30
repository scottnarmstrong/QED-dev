/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertStatement

/-!
# Changing the level of the marked gauge vertex
-/

@[expose] public section

open QED.WickModel QED.Graded QED.PowerCounting QED.LeptonFamilies
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-- Change the kind of just the specified vertex. -/
def changeKind (κ : Fin N → Wick.VertexKind) (v : Fin N) (kind : Wick.VertexKind) :=
  Function.update κ v kind

/-- The changed vertex has the specified kind. -/
@[simp] theorem changeKind_at (κ : Fin N → Wick.VertexKind) (v : Fin N)
    (kind : Wick.VertexKind) : changeKind κ v kind v = kind := by
  simp [changeKind]

/-- Every other vertex has its original kind. -/
theorem changeKind_away (κ : Fin N → Wick.VertexKind) {v t : Fin N}
    (kind : Wick.VertexKind) (h : t ≠ v) : changeKind κ v kind t = κ t := by
  simp [changeKind, Function.update_of_ne h]

/-- Restoring the original kind at the changed vertex restores the sequence. -/
theorem changeKind_back (κ : Fin N → Wick.VertexKind) (v : Fin N)
    (kind : Wick.VertexKind) : changeKind (changeKind κ v kind) v (κ v) = κ := by
  funext t
  by_cases ht : t = v
  · subst t
    simp
  · rw [changeKind_away _ _ ht, changeKind_away _ _ ht]

/-- Preserve the levels at other vertices and assign the specified level at the changed
vertex, if it is a counterterm. -/
def changeGrade (g : Grading κ) (v : Fin N) (kind : Wick.VertexKind) (k : ℕ) :
    Grading (changeKind κ v kind) :=
  fun t => if t.1 = v then k else level g t.1

/-- Levels at vertices other than the distinguished vertex are unchanged. -/
theorem changeGrade_away (g : Grading κ) {v t : Fin N} (kind : Wick.VertexKind)
    (k : ℕ) (ht : t ≠ v) :
    level (changeGrade g v kind k) t = level g t := by
  by_cases h : κ t = .gauge
  · have h' := (changeKind_away κ kind ht).trans h
    simp only [level, dite_eq_left h', dite_eq_left h]
  · have h' : changeKind κ v kind t ≠ .gauge :=
      fun e => h ((changeKind_away κ kind ht).symm.trans e)
    rw [level, dite_eq_right h']
    simp [changeGrade, ht]

/-- The new level at the changed vertex is zero for an ordinary vertex and otherwise
the specified level. -/
theorem changeGrade_at (g : Grading κ) (v : Fin N) (kind : Wick.VertexKind) (k : ℕ) :
    level (changeGrade g v kind k) v = if kind = .gauge then 0 else k := by
  by_cases h : kind = .gauge
  · have h' := (changeKind_at κ v kind).trans h
    simp only [level, dite_eq_left h', ite_eq_left h]
  · have h' : changeKind κ v kind v ≠ .gauge :=
      fun e => h ((changeKind_at κ v kind).symm.trans e)
    simp only [level, dite_eq_right h', ite_eq_right h, changeGrade, ite_true]

/-- The grading is uniquely determined by the levels at all vertices. -/
theorem grade_ext (g g' : Grading κ) (h : ∀ t, level g t = level g' t) : g = g' := by
  funext t
  simpa [level, t.2] using h t.1

/-- The levels determine the graded order by summation over all vertex labels. -/
theorem gradedOrder_levels (g : Grading κ) :
    gradedOrder κ g = ∑ t, ((κ t).order + 2 * level g t) := by
  classical
  unfold gradedOrder
  rw [Finset.sum_add_distrib]
  congr 1
  calc
    (∑ t : CtVertex κ, 2 * g t) = ∑ t : CtVertex κ, 2 * level g t.1 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [level, t.2]
    _ = ∑ t ∈ Finset.univ.filter (fun t : Fin N => κ t ≠ .gauge), 2 * level g t :=
      (Finset.sum_subtype (p := fun t : Fin N => κ t ≠ .gauge)
        (Finset.univ.filter fun t : Fin N => κ t ≠ .gauge)
        (fun _ => by simp) (fun t => 2 * level g t)).symm
    _ = ∑ t, 2 * level g t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : κ t = .gauge <;> simp [ht, level]

/-- Every vertex contributes at least one power of the charge. -/
theorem vertexCount_le_order (g : Grading κ) : N ≤ gradedOrder κ g := by
  rw [gradedOrder_levels]
  calc
    N = ∑ _t : Fin N, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun t _ => by cases κ t <;> simp [Wick.VertexKind.order] <;> omega

/-- Twice an assigned level is at most the graded order. -/
theorem twice_grade_le_order (g : Grading κ) (t : CtVertex κ) :
    2 * g t ≤ gradedOrder κ g := by
  have h := Finset.single_le_sum (f := fun x : CtVertex κ => 2 * g x)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  unfold gradedOrder
  omega

/-- The order rises by the cost of a vertex counterterm when replacing an ordinary
gauge vertex by a level-k gauge counterterm. -/
theorem promote_order (g : Grading κ) (v : Fin N) (hv : κ v = .gauge) (k : ℕ) :
    gradedOrder (changeKind κ v .gaugeCt) (changeGrade g v .gaugeCt k) =
      gradedOrder κ g + 2 * (k + 1) := by
  rw [gradedOrder_levels, gradedOrder_levels]
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  have he : (∑ t ∈ Finset.univ.erase v,
      ((changeKind κ v .gaugeCt t).order +
        2 * level (changeGrade g v .gaugeCt k) t)) =
      ∑ t ∈ Finset.univ.erase v, ((κ t).order + 2 * level g t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := (Finset.mem_erase.mp ht).1
    rw [changeKind_away _ _ ht', changeGrade_away _ _ _ ht']
  rw [he, changeKind_at, changeGrade_at, hv]
  simp [Wick.VertexKind.order, level, hv]
  omega

/-- Removing a gauge counterterm of level k lowers the order by its additional charge
power. -/
theorem demote_order (g : Grading κ) (v : Fin N) (hv : κ v = .gaugeCt) :
    gradedOrder κ g =
      gradedOrder (changeKind κ v .gauge) (changeGrade g v .gauge 0) +
        2 * (level g v + 1) := by
  rw [gradedOrder_levels, gradedOrder_levels]
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  have he : (∑ t ∈ Finset.univ.erase v,
      ((changeKind κ v .gauge t).order +
        2 * level (changeGrade g v .gauge 0) t)) =
      ∑ t ∈ Finset.univ.erase v, ((κ t).order + 2 * level g t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := (Finset.mem_erase.mp ht).1
    rw [changeKind_away _ _ ht', changeGrade_away _ _ _ ht']
  rw [he, changeKind_at, changeGrade_at, hv]
  simp [Wick.VertexKind.order]
  omega

end

end QED.Textbook.Insertion

end
