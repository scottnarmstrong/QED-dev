/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Stored
import Mathlib.Tactic.Ring

/-!
# Factor banks and denominators

A denominator has a natural-number coefficient and a list of factor indices.
Repeated indices count with multiplicity. Index 20 denotes the dimension shift.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC

open Polynomial
open QED.Algebra.RowCert (Pol2 ev py)
open QED.Algebra.RatCert.Replay

noncomputable section

/-- A table of factor polynomials with the dimension shift at index 20. -/
structure Bank where
  f : ℕ → Factor
  dim : (f 20).pol = py

/-- The mapped entries represent the same polynomials as the first 64 local factors. -/
def Chart (A : Bank) (F : ℕ → Factor) (c : ℕ → ℕ) : Prop :=
  ∀ i < 64, (A.f (c i)).pol = (F i).pol

/-- A natural-number multiplier and a list of factor indices counted with multiplicity. -/
structure Den where
  k : ℕ
  ids : List ℕ
  deriving Inhabited

def unit : Den := ⟨1, []⟩

def Den.times (D E : Den) : Den := ⟨D.k * E.k, D.ids ++ E.ids⟩

/-- The multiplicity of the dimension factor in the list. -/
def Den.pole (D : Den) : ℕ := D.ids.count 20

def Den.pol (A : Bank) (D : Den) : Pol2 :=
  D.k * (D.ids.map fun i => (A.f i).pol).prod

/-- Insert an index before the first index greater than or equal to it. -/
def addId (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: addId i js

def sortedIds (ids : List ℕ) := ids.foldr addId []

/-- The two denominators multiply to the third by integer and multiset comparison. -/
def Den.fits (D C W : Den) : Bool :=
  D.k * C.k == W.k && sortedIds (D.ids ++ C.ids) == sortedIds W.ids

/-- Expand the low 320 bits as 64 five-bit exponents and map their factors into the bank. -/
def fromWord (c : ℕ → ℕ) (k w : ℕ) : Den :=
  ⟨k, (List.range 64).flatMap fun i => List.replicate (w / 32 ^ i % 32) (c i)⟩

theorem times_pol (A : Bank) (D E : Den) :
    (D.times E).pol A = D.pol A * E.pol A := by
  simp only [Den.pol, Den.times, Nat.cast_mul, List.map_append, List.prod_append]
  ac_rfl

theorem times_pole (D E : Den) : (D.times E).pole = D.pole + E.pole := by
  simp [Den.pole, Den.times]

theorem addId_perm (i : ℕ) (L : List ℕ) : (addId i L).Perm (i :: L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons j js ih =>
    rw [addId]
    split
    · exact List.Perm.refl _
    · exact (ih.cons j).trans (List.Perm.swap _ _ _)

theorem sorted_perm (L : List ℕ) : (sortedIds L).Perm L := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons j js ih => exact (addId_perm j _).trans (ih.cons j)

theorem fits_pol (A : Bank) {D C W : Den} (h : D.fits C W = true) :
    D.pol A * C.pol A = W.pol A := by
  simp only [Den.fits, Bool.and_eq_true, beq_iff_eq] at h
  have hp : (D.ids ++ C.ids).Perm W.ids := by
    have h₁ := sorted_perm (D.ids ++ C.ids)
    rw [h.2] at h₁
    exact h₁.symm.trans (sorted_perm W.ids)
  rw [← times_pol, Den.pol, Den.pol, Den.times, h.1, (hp.map _).prod_eq]

end

end QED.FourLoop.GroupV.Path.FormC

end
