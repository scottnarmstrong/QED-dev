/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegLowTag
public import Mathlib.Data.List.GetD

/-! # Checking a singular head on ranges of columns -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN_eq)

noncomputable section

private theorem slopes_parts (ms : List ℕ) (lim : ℕ) (us : List ℕ) (c : List ℕ → Bool) :
    slopesK ms lim us c = ((us.all fun u => Nat.beq (Nat.land u lim) u) &&
      c (us.map fun u => slopeL u ms u)) := by
  induction us generalizing c with
  | nil => rfl
  | cons u us ih =>
    change (Nat.beq (Nat.land u lim) u && slopeK u ms u
      (fun s => slopesK ms lim us fun v => c (s :: v))) = _
    rw [slopeK_eq, ih]
    exact (Bool.and_assoc ..).symm

private theorem logs_parts (ms : List ℕ) (lim : ℕ) (L : List (List ℕ))
    (c : List (List ℕ × List ℕ) → Bool) :
    logsK ms lim L c = ((L.all fun us => us.all fun u => Nat.beq (Nat.land u lim) u) &&
      c (valsOf ms L)) := by
  induction L generalizing c with
  | nil => rfl
  | cons us L ih =>
    change slopesK ms lim us (fun ss => logsK ms lim L fun v => c ((us, ss) :: v)) = _
    rw [slopes_parts, ih]
    exact (Bool.and_assoc ..).symm

/-- Each wide digit fits the mask, on every leaf of the stored tree. -/
def headDigitsFit (lim : ℕ) : ITree (Fn (List (List ℕ))) → Bool
  | .leaf r => r.u.all fun us => us.all fun u => Nat.beq (Nat.land u lim) u
  | .node _ l r => headDigitsFit lim l && headDigitsFit lim r

/-- The tree check separates the digit masks from the wide values. -/
theorem headTreeParts (ms : List ℕ) (lim : ℕ) (W : ITree (Fn (List (List ℕ))))
    (c : ITree Vals → Bool) :
    treeK ms lim W c = (headDigitsFit lim W && c (W.map (Fn.map (valsOf ms)))) := by
  induction W generalizing c with
  | leaf r =>
    change logsK ms lim r.u (fun v => c (.leaf ⟨r.a, r.q, r.k, r.o, v⟩)) = _
    rw [logs_parts]
    rfl
  | node m l r ihl ihr =>
    change treeK ms lim l (fun a => treeK ms lim r fun b => c (.node m a b)) = _
    rw [ihl, ihr]
    exact (Bool.and_assoc ..).symm

/-- The mask for the allowed wide digits. -/
def headLimit (L : LegData) : ℕ :=
  digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M

/-- The common bound of the coefficient sums in a head check. -/
def headMagnitude (L : LegData) (m : ℕ) : ℕ :=
  Nat.mul (Nat.pow 2 L.v) (Nat.mul (Nat.pow (Nat.max (Nat.add L.C L.R) L.Q) L.D) m)

/-- The powers used to evaluate each leading polynomial. -/
def headPowers (L : LegData) : List ℕ :=
  (List.range' 0 (Nat.succ L.D)).map fun k =>
    Nat.mul (Nat.pow (Nat.add L.C (Nat.mul L.R (Nat.pow 2 L.w))) k)
      (Nat.pow L.Q (Nat.sub L.D k))

/-- The numerator scale of the head coefficients. -/
def headNumeratorScale (B : Block) : ℕ :=
  Nat.mul (Nat.pow 2 B.P) (Nat.pow B.L.Q (Nat.add B.L.D B.a))

/-- The denominator scale of the head coefficients. -/
def headDenominatorScale (B : Block) (n : ℕ) : ℕ := Nat.mul n (Nat.pow B.L.R B.a)

/-- The integer coefficients of a specified term in the head data. -/
def headTarget (B : Block) (T : Tab) (n r j t b : ℕ) : List ℤ :=
  headL B.L.R B.a (headNumeratorScale B) (headDenominatorScale B n) (T.at (Nat.add r t) j b)

/-- Check the degree and integrality of the head data in one column. -/
def headEntries (B : Block) (T : Tab) (n r j : ℕ) : Bool :=
  allBelow (fun t => allBelow (fun b =>
    headE B.L.R B.a (headNumeratorScale B) (headDenominatorScale B n)
      (T.at (Nat.add r t) j b)) (B.L.U.get j).o) B.L.es.length

/-- The chart's wide coefficients and shared scale pass their checks. -/
def headBase (L : LegData) (m : ℕ) : Bool :=
  (Nat.ble L.v L.w && Nat.blt (Nat.mul 2 (headMagnitude L m)) (Nat.pow 2 L.w)) &&
    (Nat.beq (Nat.land L.pieces.2 (headLimit L)) L.pieces.2 && headDigitsFit (headLimit L) L.wide)

/-- Check the head coefficients for this range of stored columns. -/
def headRange (B : Block) (S : List Col) (m : ℕ) (T : Tab) (n r a k : ℕ) : Bool :=
  (List.range' a k).all fun j => headEntries B T n r j &&
    lowColT (Nat.pow 2 B.L.w) (headMagnitude B.L m) B.L.pieces.2 B.L.D B.L.es.length
      (headPowers B.L) (.leaf ((B.L.wide.get j).map (valsOf []))) (headTarget B T n r) j
      (S.getD j default)

/-- The head range checks combine on adjacent ranges. -/
theorem headRange_append {B : Block} {S : List Col} {m : ℕ} {T : Tab} {n r a k l : ℕ}
    (h : headRange B S m T n r a k = true) (h' : headRange B S m T n r (a + k) l = true) :
    headRange B S m T n r a (k + l) = true := by
  unfold headRange at *
  rw [← List.range'_append_1, List.all_append, h, h']
  rfl

private theorem allBelow_columns {F : ℕ → Bool} {n : ℕ} (h : ∀ j < n, F j = true) :
    allBelow F n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply (Bool.and_eq_true _ _).to_iff.2
    exact ⟨h n (Nat.lt_succ_self n), ih fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

private theorem lowCols_of_columns {base bound low d count : ℕ} {Y : List ℕ} {U : ITree Vals}
    {target : ℕ → ℕ → ℕ → List ℤ} (S : List Col) (a : ℕ)
    (h : ∀ j < S.length,
      lowColT base bound low d count Y U target (a + j) (S.getD j default) = true) :
    lowColsT base bound low d count Y U target S a = true := by
  induction S generalizing a with
  | nil => rfl
  | cons c S ih =>
    apply (Bool.and_eq_true _ _).to_iff.2
    refine ⟨?_, ih _ fun j hj => ?_⟩
    · simpa only [Nat.add_zero, List.getD_cons_zero] using h 0 (Nat.zero_lt_succ _)
    · have h' := h (j + 1) (Nat.succ_lt_succ hj)
      rwa [show a + (j + 1) = a.succ + j by omega, List.getD_cons_succ] at h'

/-- The shared chart checks and the column checks imply the standard head test. -/
theorem headTestT_of_ranges {B : Block} {N m n r : ℕ} {S : List Col} {T : Tab}
    (hN : S.length = N) (hbase : headBase B.L m = true)
    (h : headRange B S m T n r 0 N = true) : B.headTestT N S m T n r = true := by
  rw [headRange, ← List.range_eq_range'] at h
  have hcol (j : ℕ) (hj : j < N) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  have hentries : allBelow (headEntries B T n r) N = true :=
    allBelow_columns fun j hj => (hcol j hj).1
  have hlow : lowColsT (Nat.pow 2 B.L.w) (headMagnitude B.L m) B.L.pieces.2 B.L.D B.L.es.length
      (headPowers B.L) (B.L.wide.map (Fn.map (valsOf []))) (headTarget B T n r) S 0 = true := by
    apply lowCols_of_columns
    intro j hj
    simp only [Nat.zero_add]
    have hc := (hcol j (hN ▸ hj)).2
    unfold lowColT at hc ⊢
    rw [ITree.get_map]
    exact hc
  unfold Block.headTestT lowTestT
  simp only [bindN_eq]
  rw [withPieces_eq]
  simp only [withFun_eq, withWideT_eq, withWide_eq, headTreeParts]
  change (allBelow (headEntries B T n r) N &&
    ((Nat.ble B.L.v B.L.w && Nat.blt (Nat.mul 2 (headMagnitude B.L m)) (Nat.pow 2 B.L.w)) &&
      (Nat.beq (Nat.land B.L.pieces.2 (headLimit B.L)) B.L.pieces.2 &&
        (headDigitsFit (headLimit B.L) B.L.wide && _)))) = true
  simp only [headBase, Bool.and_eq_true] at hbase ⊢
  exact ⟨hentries, hbase.1, hbase.2.1, hbase.2.2, hlow⟩

/-- The first block and the remaining blocks give the head test for the list. -/
theorem headTestsT_cons {B : Block} {Bs : List Block} {N m n r : ℕ} {S : List Col} {T : Tab}
    (h : B.headTestT N S m T n r = true)
    (h' : headTestsT N S m T n Bs (r + B.L.es.length) = true) :
    headTestsT N S m T n (B :: Bs) r = true :=
  (Bool.and_eq_true _ _).to_iff.2 ⟨h, h'⟩

end

end QED.FourLoop.GroupV.LegsGraded.Feed478
