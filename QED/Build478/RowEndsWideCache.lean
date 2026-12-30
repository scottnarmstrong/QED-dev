/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEndsFiniteResidual

/-! # Checking residuals with separately verified wide multiplier values -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The wide numbers and slope numbers of the packed multipliers. -/
def cachedValuesOf (L : LegData) (U : ITree (Fn ℕ)) : ITree Vals :=
  ({L with U := U}).wide.map (Fn.map (valsOf (masks L.w L.M L.T)))

/-- The fields of a function's wide values. -/
def valueFields (x : Vals) := (x.a, x.q, x.k, x.o, x.u)

private theorem valueFields_injective : Function.Injective valueFields := by
  intro a b h
  cases a
  cases b
  simpa [valueFields] using h

/-- Compare the wide values and indices of two trees. -/
def cachedValuesEq : ITree Vals → ITree Vals → Bool
  | .leaf a, .leaf b => decide (valueFields a = valueFields b)
  | .node k l r, .node k' l' r' =>
    decide (k = k') && (cachedValuesEq l l' && cachedValuesEq r r')
  | _, _ => false

/-- A successful comparison identifies the two wide value trees. -/
theorem cachedValuesEq_sound {U V : ITree Vals} (h : cachedValuesEq U V = true) : U = V := by
  induction U generalizing V with
  | leaf a =>
    cases V with
    | leaf b => exact congrArg ITree.leaf (valueFields_injective (of_decide_eq_true h))
    | node k l r => simp [cachedValuesEq] at h
  | node k l r ihl ihr =>
    cases V with
    | leaf a => simp [cachedValuesEq] at h
    | node k' l' r' =>
      change (decide (k = k') && (cachedValuesEq l l' && cachedValuesEq r r')) = true at h
      obtain ⟨hk, rest⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨hl, hr⟩ := (Bool.and_eq_true _ _).mp rest
      have hk' : k = k' := of_decide_eq_true hk
      rw [hk', ihl hl, ihr hr]

/-- The wide values of a node agree when the values on its two subtrees agree. -/
theorem cachedValues_node {L : LegData} {U V : ITree (Fn ℕ)} {A B : ITree Vals} {k : ℕ}
    (h : cachedValuesOf L U = A) (h' : cachedValuesOf L V = B) :
    cachedValuesOf L (.node k U V) = .node k A B := by
  change ITree.node k (cachedValuesOf L U) (cachedValuesOf L V) = _
  rw [h, h']

/-- Check a consecutive range of residual columns with given wide values. -/
def cachedResidualPart (S : List Col) (L : LegData) (U : ITree Vals) (a : ℕ) : Bool :=
  columnsT (finiteResidualPar L) (finiteResidualKind L) L.D L.s L.s' (headPowers L) U S a

/-- The check with the verified wide values implies the original residual check. -/
theorem cachedFiniteResidual_sound {S : List Col} {L : LegData} {U : ITree Vals} {a : ℕ}
    (hBase : finiteDigitBase L = true) (hU : cachedValuesOf L L.U = U)
    (h : cachedResidualPart S L U a = true) : finPart S L a = true := by
  apply finiteResidual_sound hBase
  change cachedResidualPart S L (cachedValuesOf L L.U) a = true
  rw [hU]
  exact h

/-- The checks on a consecutive column list made with the same wide values. -/
def CachedResidualSlice (L : LegData) (U : ITree Vals) (a n : ℕ) (S : List Col) : Prop :=
  S.length = n ∧ cachedResidualPart S L U a = true

/-- Join two adjacent ranges of cached residual checks. -/
theorem CachedResidualSlice.join {L : LegData} {U : ITree Vals} {S T : List Col} {a n m : ℕ}
    (h : CachedResidualSlice L U a n S) (h' : CachedResidualSlice L U (a + n) m T) :
    CachedResidualSlice L U a (n + m) (S ++ T) := by
  refine ⟨by rw [List.length_append, h.1, h'.1], ?_⟩
  have hs := h.2
  have ht := h'.2
  unfold cachedResidualPart at hs ht ⊢
  rw [columnsT_eq] at hs ht ⊢
  rw [columns_append, h.1, hs, ht]
  rfl

/-- Join two adjacent ranges of one cached residual check. -/
theorem CachedResidualSlice.recombine {L : LegData} {U : ITree Vals} {S : List Col} {a n m : ℕ}
    (h : CachedResidualSlice L U a n (S.take n))
    (h' : CachedResidualSlice L U (a + n) m (S.drop n)) :
    CachedResidualSlice L U a (n + m) S := by
  simpa only [List.take_append_drop] using h.join h'

end

end QED.FourLoop.GroupV.LegsGraded.Feed478
