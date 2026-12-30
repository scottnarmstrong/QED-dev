/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowEndsHeadSlices
public import QED.Build478.FeedEndCore
public import QED.FourLoop.GroupV.Rows.LegParts

/-! # Residual checks with the common word conditions proved once -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows
open QED.Quadrature.ComplexPanel (bindN_eq)

noncomputable section

/-- The masks and the packed digits meet the common conditions. -/
def finiteDigitBase (L : LegData) : Bool :=
  Nat.beq (Nat.land L.pieces.2 (headLimit L)) L.pieces.2 && headDigitsFit (headLimit L) L.wide

/-- The common parameters of the finite residual checks. -/
def finiteResidualPar (L : LegData) : Par :=
  ⟨L.w, L.n, L.h, Nat.mul (Nat.mul L.h L.R) (Nat.pow 2 L.w), 0,
    L.pieces.2, slopeL L.pieces.2 (masks L.w L.M L.T) L.pieces.2, L.es⟩

/-- The derivative factors of the finite residual checks. -/
def finiteResidualKind (L : LegData) : Kind :=
  ⟨L.Q, (finiteResidualPar L).bp, fun _ => derL⟩

/-- Check the residuals of the indicated consecutive columns. -/
def finiteResidualPart (S : List Col) (L : LegData) (a : ℕ) : Bool :=
  columnsT (finiteResidualPar L) (finiteResidualKind L) L.D L.s L.s' (headPowers L)
    (L.wide.map (Fn.map (valsOf (masks L.w L.M L.T)))) S a

/-- The common word check and the column checks imply the original finite residual test. -/
theorem finiteResidual_sound {S : List Col} {L : LegData} {a : ℕ}
    (hBase : finiteDigitBase L = true) (h : finiteResidualPart S L a = true) :
    finPart S L a = true := by
  unfold finiteResidualPart at h
  rw [columnsT_eq] at h
  unfold finPart
  simp only [bindN_eq, legPart_eq]
  unfold legColumns
  simp only [bindN_eq]
  rw [withPieces_eq, withMasks_eq, slopeK_eq, withFun_eq, withWide_eq, headTreeParts]
  change (Nat.beq (Nat.land L.pieces.2 (headLimit L)) L.pieces.2 &&
    (headDigitsFit (headLimit L) L.wide && _)) = true
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hBase
  rw [h1, h2]
  change (true && (true && columns (finiteResidualPar L) (finiteResidualKind L) L.D L.s L.s'
    (headPowers L) (L.wide.map (Fn.map (valsOf (masks L.w L.M L.T)))) S a)) = true
  rw [h]
  rfl

/-- The residual conditions on a consecutive slice of the columns. -/
def FiniteResidualSlice (L : LegData) (a n : ℕ) (S : List Col) : Prop :=
  S.length = n ∧ finiteResidualPart S L a = true

/-- Join the residual checks of adjacent slices. -/
theorem FiniteResidualSlice.join {L : LegData} {S T : List Col} {a n m : ℕ}
    (h : FiniteResidualSlice L a n S) (h' : FiniteResidualSlice L (a + n) m T) :
    FiniteResidualSlice L a (n + m) (S ++ T) := by
  refine ⟨by rw [List.length_append, h.1, h'.1], ?_⟩
  have hs := h.2
  have ht := h'.2
  unfold finiteResidualPart at hs ht ⊢
  rw [columnsT_eq] at hs ht ⊢
  rw [columns_append, h.1, hs, ht]
  rfl

/-- Join two consecutive checks of the same list. -/
theorem FiniteResidualSlice.recombine {L : LegData} {S : List Col} {a n m : ℕ}
    (h : FiniteResidualSlice L a n (S.take n))
    (h' : FiniteResidualSlice L (a + n) m (S.drop n)) : FiniteResidualSlice L a (n + m) S := by
  simpa only [List.take_append_drop] using h.join h'

end

end QED.FourLoop.GroupV.LegsGraded.Feed478
