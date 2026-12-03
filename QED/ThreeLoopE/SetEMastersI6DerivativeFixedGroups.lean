/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeFixedAssembly

/-!
# Grouping scale terms by their moving endpoint word

All terms in a group use the same fixed transport. Grouping by the
scale word preserves the endpoint sum and permits small arithmetic
certificates.
-/

public section

namespace QED.ThreeLoopE

open I6PeriodExpr

/-- All terms with one specified scale word. -/
@[expose] def i6ScaleGroup (w : List I6MovingLetter) (P : I6PeriodExpr) : I6PeriodExpr :=
  P.filter fun p => decide (p.scaleWord = w)

/-- The endpoint polynomial for one group, with its coefficients collected. -/
@[expose] def i6ClosedScaleGroup (w : List I6MovingLetter) (P : I6PeriodExpr) : I6PeriodExpr :=
  normalize (i6FixedClose (fun _ => i6FixedTransfer w.length w) (i6ScaleGroup w P))

private theorem i6_group_perm (W : List (List I6MovingLetter)) (P : I6PeriodExpr)
    (hW : W.Nodup) (hP : ∀ p ∈ P, p.scaleWord ∈ W) :
    (W.flatMap (fun w => i6ScaleGroup w P)).Perm P := by
  induction W generalizing P with
  | nil =>
    cases P with
    | nil => exact List.Perm.refl _
    | cons p P => exact (List.not_mem_nil (hP p List.mem_cons_self)).elim
  | cons w W ih =>
    let f (p : I6PeriodTerm) := decide (p.scaleWord = w)
    let Q := P.filter fun p => !f p
    have hn := List.nodup_cons.mp hW
    have hQ (p : I6PeriodTerm) (hp : p ∈ Q) : p.scaleWord ∈ W := by
      obtain ⟨hp,he⟩ := List.mem_filter.mp hp
      have hw : p.scaleWord ≠ w := by simpa [f] using he
      exact (List.mem_cons.mp (hP p hp)).resolve_left hw
    have e (v : List I6MovingLetter) (hv : v ∈ W) : i6ScaleGroup v P = i6ScaleGroup v Q := by
      unfold i6ScaleGroup Q
      rw [List.filter_filter]
      apply List.filter_congr
      intro p _
      by_cases h : p.scaleWord = v
      · have hvw : v ≠ w := fun hh => hn.1 (hh ▸ hv)
        simp [h, f, hvw]
      · simp [h]
    have E : W.flatMap (fun v => i6ScaleGroup v P) =
        W.flatMap (fun v => i6ScaleGroup v Q) := List.flatMap_congr e
    rw [List.flatMap_cons, E]
    exact ((ih Q hn.2 hQ).append_left _).trans (List.filter_append_perm f P)

private theorem i6_group_value_eval (w : List I6MovingLetter) (P : I6PeriodExpr)
    (hP : ∀ p ∈ P, p.scaleWord.head? ≠ some I6MovingLetter.one) :
    i6BlockValue (i6ClosedScaleGroup w P) =
      i6BlockValue (i6FixedExpand (i6SharePrimitive (i6TransportScale (i6ScaleGroup w P)))) := by
  rw [i6ClosedScaleGroup, i6_blockValue_normalize]
  apply i6_fixedClose_eval
  · intro p hp S
    obtain ⟨hp,he⟩ := List.mem_filter.mp hp
    have e : p.scaleWord = w := of_decide_eq_true he
    rw [← e]
    exact i6_fixedTransfer_eq _ _ le_rfl (hP p hp) S
  · intro p hp
    exact hP p (List.mem_filter.mp hp).1

private theorem i6_closeScaleGroups_aux (W : List (List I6MovingLetter)) (P : I6PeriodExpr)
    (hP : ∀ p ∈ P, p.scaleWord.head? ≠ some I6MovingLetter.one) :
    i6BlockValue (W.flatMap (fun w => i6ClosedScaleGroup w P)) =
      i6BlockValue (i6FixedExpand (i6SharePrimitive
        (i6TransportScale (W.flatMap (fun w => i6ScaleGroup w P))))) := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    simp only [List.flatMap_cons, i6_blockValue_append, i6TransportScale, List.flatMap_append,
      i6SharePrimitive, List.map_append, i6FixedExpand]
    have e := i6_group_value_eval w P hP
    simpa only [i6TransportScale, i6SharePrimitive, i6FixedExpand] using congrArg₂ (· + ·) e ih

/-- The transported groups sum to the original endpoint value. -/
theorem i6_closeScaleGroups_eval (W : List (List I6MovingLetter)) (P : I6PeriodExpr)
    (hW : W.Nodup) (hC : ∀ p ∈ P, p.scaleWord ∈ W)
    (hP : ∀ p ∈ P, p.scaleWord.head? ≠ some I6MovingLetter.one) :
    i6BlockValue (W.flatMap (fun w => i6ClosedScaleGroup w P)) =
      i6BlockValue (i6FixedExpand (i6SharePrimitive (i6TransportScale P))) := by
  rw [i6_closeScaleGroups_aux W P hP]
  have h := i6_group_perm W P hW hC
  unfold i6BlockValue evaluate i6FixedExpand i6SharePrimitive i6TransportScale
  exact ((((h.flatMap_right _).map _).flatMap_right _).map _).sum_eq

/-- The retained scale words have no leading unit pole. -/
theorem i6_regularScale_words (P : I6PeriodExpr) :
    ∀ q ∈ regularScale P, q.scaleWord.head? ≠ some I6MovingLetter.one := by
  intro q hq
  unfold regularScale at hq
  obtain ⟨p,_,hq⟩ := List.mem_flatMap.mp hq
  unfold I6PeriodTerm.regularScale at hq
  obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp hq
  split at he
  next _ =>
    cases he
    exact head_ne_one_of_mem_i6MovingRegExpandWord p.scaleWord ht
  next _ => contradiction

end QED.ThreeLoopE
