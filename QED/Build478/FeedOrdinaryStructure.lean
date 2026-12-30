/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.GradeTransport
import Mathlib.Data.List.GetD

/-! # The dimensions, ordering and degrees of an ordinary chart's columns -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.LegsB.Ratio

/-- The number, indices and coefficients of the columns fit the chart dimensions. -/
def ordinarySystemCheck (S : List Col) (N D : ℕ) : Bool :=
  (S.length == N) && (incrs S) && S.all fun c =>
    ((first c.e).length ≤ D + 1) && c.ent.all fun u =>
      (u.1 < N) && (first u.2).length ≤ D + 1

/-- The ordering and degree checks restricted to one consecutive slice of columns. -/
def ordinarySliceCheck (S : List Col) (N D : ℕ) : Bool :=
  incrs S && S.all fun c => ((first c.e).length ≤ D + 1) && c.ent.all fun u =>
    (u.1 < N) && (first u.2).length ≤ D + 1

private theorem incrs_append (S T : List Col) : incrs (S ++ T) = (incrs S && incrs T) := by
  induction S with
  | nil => rfl
  | cons c S ih =>
    change (incr c.ent 0 && incrs (S ++ T)) = ((incr c.ent 0 && incrs S) && incrs T)
    rw [ih, Bool.and_assoc]

/-- Adjacent slices satisfying the same column checks satisfy them on their concatenation. -/
theorem ordinarySliceCheck_append {S T : List Col} {N D : ℕ}
    (hS : ordinarySliceCheck S N D = true) (hT : ordinarySliceCheck T N D = true) :
    ordinarySliceCheck (S ++ T) N D = true := by
  simp only [ordinarySliceCheck, incrs_append, List.all_append, Bool.and_eq_true] at *
  exact ⟨⟨hS.1, hT.1⟩, hS.2, hT.2⟩

/-- Checking the columns and the total length gives the full system check. -/
theorem ordinarySystemCheck_of_slices {S : List Col} {N D : ℕ}
    (hSize : S.length = N) (h : ordinarySliceCheck S N D = true) :
    ordinarySystemCheck S N D = true := by
  simpa only [ordinarySystemCheck, ordinarySliceCheck, hSize, beq_self_eq_true,
    Bool.true_and] using h

/-- The dimension test identifies all leading and coefficient polynomial lengths. -/
theorem ordinarySystemCheck_sound {S : List Col} {N D : ℕ}
    (h : ordinarySystemCheck S N D = true) :
    S.length = N ∧ incrs S = true ∧
      (∀ j : Fin N, (eqLead S j).length ≤ D + 1) ∧
      (∀ j : Fin N, ∀ u ∈ (S.getD j default).ent,
        u.1 < N ∧ (first u.2).length ≤ D + 1) := by
  simp only [ordinarySystemCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hsize, hinc⟩, hS⟩ := h
  have hlen := Nat.eq_of_beq_eq_true hsize
  have hc (j : Fin N) : S.getD j default ∈ S := by
    rw [List.getD_eq_getElem _ _ (hlen ▸ j.isLt)]
    exact List.getElem_mem _
  refine ⟨hlen, hinc, fun j => ?_, fun j u hu => ?_⟩
  · have hcol := List.all_eq_true.mp hS _ (hc j)
    simpa only [first, at'_eq, eqLead] using of_decide_eq_true ((Bool.and_eq_true _ _).mp hcol).1
  · have hcol := List.all_eq_true.mp hS _ (hc j)
    have hu := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hcol).2 u hu
    exact ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp hu).1,
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hu).2⟩

end QED.FourLoop.GroupV.LegsGraded.Feed478
