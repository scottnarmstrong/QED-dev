/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2OuterLeafGeometry
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Set (e), master I₄: signs of the physical scale arguments

The sign of a root factor comes from its position relative to the
sector. Multiplying the integer powers of these signs reduces
positivity to the leading coefficient.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- Position in the ordered list of five physical roots. -/
def I4OuterRoot.index : I4OuterRoot → ℕ
  | .zero => 0
  | .prod => 1
  | .left => 2
  | .right => 3
  | .one => 4

/-- The sign of a root difference on the open sector. -/
def I4ReciprocalSector.rootSign (j : I4ReciprocalSector) (e : I4OuterRoot) : ℝ :=
  if e.index ≤ j.start.index then 1 else -1

theorem i4_outer_sector_signed_root_gap_pos (j : I4ReciprocalSector)
    (e : I4OuterRoot) {z p : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
    (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    0 < j.rootSign e * (p - e.value z) := by
  obtain ⟨h0, h1, h2, h3⟩ := i4_outer_half_root_chain hz
  obtain ⟨hp0, hp1⟩ := hp
  cases j <;> cases e <;>
    norm_num [I4ReciprocalSector.rootSign, I4OuterRoot.index, I4ReciprocalSector.start,
      I4ReciprocalSector.finish, I4OuterRoot.value] at hp0 hp1 ⊢ <;> linarith

theorem i4_outer_sector_root_sign_sq (j : I4ReciprocalSector) (e : I4OuterRoot) :
    j.rootSign e * j.rootSign e = 1 := by
  unfold I4ReciprocalSector.rootSign
  split <;> norm_num

/-- Sign contributed by the affine factors of the leaf. -/
noncomputable def i4P2LeafFactorSign (j : I4ReciprocalSector) (u : List (ℤ × I4OuterRoot)) : ℝ :=
  (u.map fun q => (j.rootSign q.2) ^ q.1).prod

theorem i4_p2_leaf_physical_factor_pos (j : I4ReciprocalSector) {z p C : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z))
    (u : List (ℤ × I4OuterRoot)) (hC : 0 < C * i4P2LeafFactorSign j u) :
    0 < i4ReciprocalPhysicalFactor (I4OuterRoot.value z) C u p := by
  let G (q : ℤ × I4OuterRoot) := j.rootSign q.2 * (p - q.2.value z)
  have he (q : ℤ × I4OuterRoot) : p - q.2.value z = j.rootSign q.2 * G q := by
    change _ = j.rootSign q.2 * (j.rootSign q.2 * (p - q.2.value z))
    rw [← mul_assoc, i4_outer_sector_root_sign_sq, one_mul]
  have hP : 0 < (u.map fun q => G q ^ q.1).prod := by
    clear hC
    induction u with
    | nil => exact zero_lt_one
    | cons q u ih =>
      exact mul_pos (zpow_pos (i4_outer_sector_signed_root_gap_pos j q.2 hz hp) _) ih
  simp only [i4ReciprocalPhysicalFactor, i4OuterFactor, List.map_map, Function.comp_def,
    he, mul_zpow, List.prod_map_mul, ← mul_assoc]
  change 0 < (C * i4P2LeafFactorSign j u) * (u.map fun q => G q ^ q.1).prod
  exact mul_pos hC hP

end QED.ThreeLoopE

end
