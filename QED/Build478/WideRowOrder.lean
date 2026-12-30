/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.WideRowLists
public import QED.Build478.Bridge

/-! # Bounded position checks for a wide path row -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace

/-- A list with its checked length and lookup function. -/
structure RowLookup where
  count : Nat
  terms : List Term
  atPos : Nat → Option Term
  length_eq : terms.length = count
  position : ∀ i, atPos i = terms[i]?

namespace RowLookup

/-- A slice with its checked index and count. -/
def slice (t : Index Term) (xs : List Term) (n : Nat)
    (h : rowInputFlat t xs) (hn : t.count = n) : RowLookup where
  count := n
  terms := xs
  atPos := t.atPos
  length_eq := by
    change t.flat = xs at h
    rw [← h, Index.length, hn]
  position := fun i => by
    change t.flat = xs at h
    rw [Index.position, h]

/-- Adjacent lookups give a lookup of the concatenated slices. -/
def join (l r : RowLookup) : RowLookup where
  count := Nat.add l.count r.count
  terms := l.terms ++ r.terms
  atPos := fun i => bif Nat.blt i l.count then l.atPos i else r.atPos (Nat.sub i l.count)
  length_eq := by simp [l.length_eq, r.length_eq, Nat.add_eq]
  position := fun i => by
    by_cases h : i < l.count
    · rw [show Nat.blt i l.count = true from Nat.blt_eq.mpr h]
      simp only [Bool.cond_true, l.position]
      exact (List.getElem?_append_left (by simpa [l.length_eq] using h)).symm
    · rw [show Nat.blt i l.count = false from Bool.eq_false_iff.mpr fun q =>
            h (Nat.blt_eq.mp q)]
      simp only [Bool.cond_false, r.position]
      rw [List.getElem?_append_right (by simp [l.length_eq]; omega), l.length_eq]
      rfl

end RowLookup

/-- The supplied length and bit sum of the position slice. -/
def rowPositionStat (p : List Nat) (n bits : Nat) : Prop :=
  p.length = n ∧ (p.map (fun i => Nat.shiftLeft 1 i)).sum = bits

/-- Accept a position slice whose length and bit sum match. -/
theorem rowPositionChecked (p : List Nat) (n bits : Nat)
    (h : (p.length == n && (p.map (fun i => Nat.shiftLeft 1 i)).sum == bits) = true) :
    rowPositionStat p n bits := by
  simpa only [rowPositionStat, Bool.and_eq_true, beq_iff_eq] using h

/-- Position statistics add when slices are concatenated. -/
theorem rowPositionJoin (p q : List Nat) (n m a b : Nat)
    (hp : rowPositionStat p n a) (hq : rowPositionStat q m b) :
    rowPositionStat (p ++ q) (Nat.add n m) (Nat.add a b) := by
  unfold rowPositionStat at *
  simp only [List.length_append, List.map_append, List.sum_append, hp.1, hp.2, hq.1, hq.2]
  exact ⟨rfl, rfl⟩

/-- Every position refers to the corresponding term. -/
def rowLookupLink (t : RowLookup) (p : List Nat) (xs : List Term) : Prop :=
  p.map t.atPos = xs.map some

/-- A position slice reads the input of one part. -/
theorem rowLookupPart (t : RowLookup) (p : List Nat) (a : Part)
    (h : rowLookupLink t p a.input) : rowLookupLink t p (start [a]) := by
  simpa only [start, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

/-- Two checked lists of parts give the checked concatenation. -/
theorem rowLookupJoin (t : RowLookup) (p q : List Nat) (a b : List Part)
    (hp : rowLookupLink t p (start a)) (hq : rowLookupLink t q (start b)) :
    rowLookupLink t (p ++ q) (start (a ++ b)) := by
  unfold rowLookupLink at *
  unfold start at hp hq ⊢
  simp only [List.flatMap_append, List.map_append, ← hp, ← hq]

/-- The lookup contains the outputs of the supplied parts. -/
def rowLookupFinished (t : RowLookup) (ps : List Part) : Prop :=
  t.terms = finish ps

/-- The output lookup for two adjacent lists of parts. -/
theorem rowLookupFinishJoin (l r : RowLookup) (a b : List Part)
    (hl : rowLookupFinished l a) (hr : rowLookupFinished r b) :
    rowLookupFinished (RowLookup.join l r) (a ++ b) := by
  unfold rowLookupFinished at *
  unfold finish at hl hr ⊢
  change l.terms ++ r.terms = (a ++ b).flatMap Part.output
  rw [List.flatMap_append, hl, hr]

/-- The joined left sides of checked merge groups are read in their supplied order. -/
theorem rowLookupLeftJoin (t : RowLookup) (p q : List Nat) (a b : List Merge)
    (hp : rowLookupLink t p (left a)) (hq : rowLookupLink t q (left b)) :
    rowLookupLink t (p ++ q) (left (a ++ b)) := by
  unfold rowLookupLink at *
  unfold left at hp hq ⊢
  simp only [List.flatMap_append, List.map_append, ← hp, ← hq]

/-- Matching statistics and lookups certify a permutation of terms. -/
theorem rowLookupPerm (t : RowLookup) (xs ys : List Term)
    (p : List Nat) (n bits : Nat) (src : t.terms = xs)
    (h : rowPositionStat p n bits) (size : t.count = n)
    (mask : bits = Nat.shiftLeft 1 n - 1) (dst : rowLookupLink t p ys) :
    termPerm xs ys := by
  subst xs
  apply order_sound (p := p)
  · simp only [positions, t.length_eq, size, h.1, h.2, mask, beq_self_eq_true,
      Bool.and_self]
  · simpa only [rowLookupLink, funext t.position] using dst

/-- Matching position statistics and lookups certify the permutation of row input. -/
theorem rowLookupReorder (t : RowLookup) (xs : List Term) (ps : List Part)
    (p : List Nat) (n bits : Nat) (src : t.terms = xs)
    (h : rowPositionStat p n bits) (size : t.count = n)
    (mask : bits = Nat.shiftLeft 1 n - 1) (dst : rowLookupLink t p (start ps)) :
    termPerm xs (start ps) := rowLookupPerm t xs (start ps) p n bits src h size mask dst

/-- A natural number equals itself. -/
theorem rowNatEq (n : Nat) : n = n := rfl

end QED.FourLoop.GroupV.Path.FormC.Trace

end
