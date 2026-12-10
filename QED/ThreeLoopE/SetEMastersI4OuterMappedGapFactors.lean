/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRayFactor
public import QED.ThreeLoopE.SetEMastersI4OuterMappedGap
public import QED.ThreeLoopE.SetEMastersI4P2OuterLeafSign

/-!
# Set (e), master I₄: rational monomials for mapped physical root gaps

The fractional-linear map puts every physical gap into the four
ray factors. The sign follows from the strict order of the roots.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- Order data for the absolute gap between two physical roots. -/
def I4OuterRoot.mappedGapAbs : I4OuterRoot → I4OuterRoot → I4RayMonomial
  | .zero, .prod | .prod, .zero => ⟨1, 1, 0, -2, 0⟩
  | .zero, .left | .left, .zero | .right, .one | .one, .right => ⟨1, 1, 0, -1, 0⟩
  | .zero, .right | .right, .zero | .left, .one | .one, .left => ⟨1, 0, 0, -1, 0⟩
  | .prod, .left | .left, .prod => ⟨1, 2, 0, -2, 0⟩
  | .prod, .right | .right, .prod => ⟨1, 0, 0, -2, 0⟩
  | .prod, .one | .one, .prod => ⟨1, 0, 0, -2, 1⟩
  | .left, .right | .right, .left => ⟨1, 0, 1, -1, 0⟩
  | _, _ => ⟨1, 0, 0, 0, 0⟩

/-- Signed physical gap after mapping the half ray to the unit interval. -/
def I4OuterRoot.mappedGap (a b : I4OuterRoot) : I4RayMonomial :=
  { a.mappedGapAbs b with
    coefficient := if a = b then 0 else if a.index < b.index then -1 else 1 }

theorem i4_outer_mapped_gap_coefficient (a b : I4OuterRoot) (h : a ≠ b) :
    (a.mappedGap b).coefficient = -1 ∨ (a.mappedGap b).coefficient = 1 := by
  simp only [I4OuterRoot.mappedGap, ite_eq_right h]
  split <;> simp only [true_or, or_true]

theorem i4_outer_mapped_gap_factor_value {x : ℝ} (hx : x ∈ Ioo 0 1) (a b : I4OuterRoot) :
    (a.mappedGap b).value x = a.value (i4OuterHalfMap x) - b.value (i4OuterHalfMap x) := by
  have hn := (add_pos zero_lt_one hx.1).ne'
  cases a <;> cases b <;>
    norm_num [I4OuterRoot.mappedGap, I4OuterRoot.mappedGapAbs, I4OuterRoot.index,
      I4RayMonomial.value, I4RayMonomial.unit, I4OuterRoot.value, i4OuterHalfMap, zpow_neg]
  all_goals field_simp [hn]
  all_goals ring

end QED.ThreeLoopE

end
