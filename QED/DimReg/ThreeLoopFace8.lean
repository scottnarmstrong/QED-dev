/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace

/-!
# The face `x₈ = 0` of the three-loop Lee–Pomeransky polynomial: data and decoder

The labels of the full set (d) certificate (`QED/ThreeLoopD/SetDCertFull.lean`) have `ν₈ ≤ 0`
but, unlike those of the pilot certificate, often `ν₇ ≥ 1`. Their values are expressed through
the Lee–Pomeransky integrals of the restriction `G₈ = G|_{x₈ = 0}` (`QED.DimReg.ThreeLoop.g8`,
136 terms in eight variables, partial degrees `(1,1,1,2,2,2,2,2)`), in the same way as the face
`x₇ = x₈ = 0` of `QED/DimReg/ThreeLoopFace.lean`. This file holds the computable data:

* `faceRestrict8`, `g8`, `d8`, `deg_g8`;
* `decodeTree8`: splitting trees in eight variables stored as preorder codes (`64` a leaf,
  `8i + j` a node `(i, j)`), packed `40` codes of `7` bits per natural number;
* `boxPoly8`, `boxPoly8_eq`: the box polynomials by list operations.
-/

@[expose] public section

namespace QED.DimReg.ThreeLoop

open QED.DimReg.Sector QED.DimReg.LineCont

/-- The terms of a polynomial in nine variables with `x₈`-exponent `0`, as a polynomial in the
first eight variables. -/
def faceRestrict8 (P : NPoly) : NPoly :=
  (P.filter fun t => t.1.getD 8 0 == 0).map fun t => (t.1.take 8, t.2)

/-- **The face polynomial** `G₈ = G|_{x₈ = 0}`. -/
def g8 : NPoly := faceRestrict8 lpPolyLit

theorem length_g8 : g8.length = 136 := by decide +kernel

/-- Bounds for the partial degrees of `G₈`. -/
def d8 : List ℕ := [1, 1, 1, 2, 2, 2, 2, 2]

theorem deg_g8 : ∀ t ∈ g8, ∀ i : Fin 8, t.1.getD i 0 ≤ d8.getD i 0 := by decide +kernel

/-! ### Trees as packed codes -/

/-- The node `(i, j)` of a code `c = 8i + j`. -/
def nodeOf8 (c : ℕ) : Fin 8 × Fin 8 := (⟨c / 8 % 8, Nat.mod_lt _ (by decide)⟩, ⟨c % 8,
  Nat.mod_lt _ (by decide)⟩)

/-- The `k` seven-bit codes of a packed number, lowest first. -/
def unpack7 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % 128 :: unpack7 k (n / 128)

/-- Decode a preorder code list into a tree, with fuel (`64` a leaf, `8i + j` a node). -/
def decodeAux8 : ℕ → List ℕ → Option (SplitTree 8 × List ℕ)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: cs =>
    if c = 64 then some (.leaf, cs) else
      match decodeAux8 n cs with
      | none => none
      | some (l, cs') =>
        match decodeAux8 n cs' with
        | none => none
        | some (r, cs'') => some (.node (nodeOf8 c).1 (nodeOf8 c).2 l r, cs'')

/-- Decode a packed tree (the leaf if the data are malformed). -/
def decodeTree8 (data : List ℕ) : SplitTree 8 :=
  match decodeAux8 (40 * data.length + 1) (data.flatMap (unpack7 40)) with
  | some (t, _) => t
  | none => .leaf

/-! ### Box polynomials -/

/-- The box exponent with flags `fl`, by list operations. -/
def boxExpL8 (fl : List Bool) (α : List ℕ) : List ℕ :=
  (List.finRange 8).map fun i : Fin 8 =>
    if fl.getD i false then d8.getD i 0 - α.getD i 0 else α.getD i 0

/-- The box polynomial on the box with flags `fl`. -/
def boxPoly8 (fl : List Bool) : NPoly := g8.map fun t => (boxExpL8 fl t.1, t.2)

theorem boxPoly8_eq (fl : List Bool) : boxPoly8 fl = boxPolyF (flagSet (N := 8) fl) d8 g8 := by
  simp only [boxPoly8, boxPolyF, boxExpL8, boxExpF, mem_flagSet]

theorem coef_g8_ne : ∀ s ∈ g8, s.2 ≠ 0 := by decide +kernel

theorem coef_boxPoly8_ne (fl : List Bool) : ∀ s ∈ boxPoly8 fl, s.2 ≠ 0 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  exact coef_g8_ne t ht

end QED.DimReg.ThreeLoop
