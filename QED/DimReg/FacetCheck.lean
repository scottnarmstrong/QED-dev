/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetCone
public import QED.DimReg.SchwingerDil

/-!
# Facet families and splits from one check

`FacetFamily.ofCheck` and `FacetFamily.Split.ofCheck` build the structures from their data and one
decidable statement each.
-/

@[expose] public section

open QED.DimReg.Sector

namespace QED.DimReg.LineCont.FacetFamily

variable {N : ℕ}

/-- The fields of a facet family that are finite checks. -/
def Ok (N : ℕ) (G : NPoly) (U : List (List ℤ)) (w : Fin N → ℕ) (h Lp : ℕ)
    (S : List (List ℤ × List (List ℤ))) : Prop :=
  ((∀ i, 1 ≤ w i) ∧ 1 ≤ h ∧ G ≠ [] ∧ (∀ t ∈ G, 1 ≤ t.2)) ∧
  (∀ t ∈ G, ∑ i : Fin N, t.1.getD i 0 ≤ Lp) ∧ (∀ u ∈ U, ∀ t ∈ G, 0 ≤ rowNat N u t.1) ∧
  (∀ u ∈ U, u.getD N 0 = 0 → (∀ i : Fin N, 0 ≤ u.getD i 0) ∧ ∃ i : Fin N, 1 ≤ u.getD i 0) ∧
  (∀ u ∈ U, 1 ≤ ∑ i : Fin N, u.getD i 0 * (w i : ℤ) + u.getD N 0 * h) ∧
  coneCheck N Lp G U S = true

instance (N : ℕ) (G : NPoly) (U : List (List ℤ)) (w : Fin N → ℕ) (h Lp : ℕ)
    (S : List (List ℤ × List (List ℤ))) : Decidable (Ok N G U w h Lp S) := by
  unfold Ok; infer_instance

/-- **A facet family from its data and one check.** -/
def ofCheck (G : NPoly) (U : List (List ℤ)) (w : Fin N → ℕ) (h Lp : ℕ)
    (S : List (List ℤ × List (List ℤ))) (H : Ok N G U w h Lp S) : FacetFamily N where
  G := G
  U := U
  w := w
  one_le_w := H.1.1
  h := h
  one_le_h := H.1.2.1
  Lp := Lp
  ne_nil := H.1.2.2.1
  coeff_pos := H.1.2.2.2
  deg := H.2.1
  valid := H.2.2.1
  zero_row := H.2.2.2.1
  slope := H.2.2.2.2.1
  complete := complete_of_coneCheck H.2.2.2.2.2

/-- **A split from its data and one check.** -/
def Split.ofCheck {F : FacetFamily N} (l : ℕ) (U Φ : NPoly)
    (H : F.G.Perm (U ++ Φ) ∧ F.Lp = l + 1 ∧ U ≠ [] ∧
      (∀ t ∈ U, ∑ i : Fin N, t.1.getD i 0 = l) ∧ (∀ t ∈ Φ, ∑ i : Fin N, t.1.getD i 0 = l + 1) ∧
      rowOf N (fun j => bif Nat.beq j N then (F.Lp : ℤ) else -1) ∈ F.U) : F.Split where
  l := l
  U := U
  Φ := Φ
  perm := H.1
  Lp_eq := H.2.1
  ne_nil := H.2.2.1
  degU := H.2.2.2.1
  degΦ := H.2.2.2.2.1
  degRow := H.2.2.2.2.2

end QED.DimReg.LineCont.FacetFamily
