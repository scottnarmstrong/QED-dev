/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxReplay
import all QED.ThreeLoopD.SetDMastersI15KValFourHxReplay

/-!
# Combining rational certificate blocks for the signed master I15 slice

A moment is the weighted sum of four moments with longer prefixes. Sorting
a polynomial preserves its evaluation, so a checked coefficient block can
replace its contribution to the larger moment.
-/

public section

namespace QED.ThreeLoopD

/-- A sorted coefficient identity gives a real evaluation identity. -/
theorem i15Hx4PolyValue_eq_sorted (u : ℝ) {P Q : I15Hx4Polynomial}
    (h : i15Hx4PolySort P = Q) : i15Hx4PolyValue u P = i15Hx4PolyValue u Q := by
  rw [← i15Hx4PolyValue_sort u P, h]

/-- Combine the four moment blocks by the weights of their appended letters. -/
@[expose] def i15Hx4JoinBlocks (m : ℚ) (A B C D : I15Hx4Polynomial) : I15Hx4Polynomial :=
  i15Hx4PolyAdd (i15Hx4PolyAdd A B)
    (i15Hx4PolyAdd (i15Hx4PolyScale m C) (i15Hx4PolyScale m D))

/-- Verified coefficient blocks for the longer prefixes determine the full moment. -/
theorem i15Hx4MomentPoly_blocks (u : ℝ) (m : ℚ) (n : ℕ) (p : List I15Hx4Letter)
    {A B C D E : I15Hx4Polynomial}
    (hA : i15Hx4PolyValue u (i15Hx4MomentPoly m n (p ++ [.zero])) = i15Hx4PolyValue u A)
    (hB : i15Hx4PolyValue u (i15Hx4MomentPoly m n (p ++ [.one])) = i15Hx4PolyValue u B)
    (hC : i15Hx4PolyValue u (i15Hx4MomentPoly m n (p ++ [.pos])) = i15Hx4PolyValue u C)
    (hD : i15Hx4PolyValue u (i15Hx4MomentPoly m n (p ++ [.neg])) = i15Hx4PolyValue u D)
    (hE : i15Hx4PolySort (i15Hx4JoinBlocks m A B C D) = E) :
    i15Hx4PolyValue u (i15Hx4MomentPoly m (n + 1) p) = i15Hx4PolyValue u E := by
  rw [← i15Hx4PolyValue_eq_sorted u hE]
  simp only [i15Hx4MomentPoly, i15Hx4JoinBlocks, i15Hx4PolyValue_add, i15Hx4PolyValue_scale,
    hA, hB, hC, hD]

end QED.ThreeLoopD
