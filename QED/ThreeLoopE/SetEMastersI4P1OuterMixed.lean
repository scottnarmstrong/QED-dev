/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterSection

/-!
# Set (e), master I₄: mixed scale endpoint atoms

The mixed scale endpoint expression is distributed into affine logarithms,
logarithm products, and the factored dilogarithms.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- The second slope of the reciprocal-coordinate scale denominator. -/
noncomputable def i4OuterSecondSlope (z p : ℝ) : ℝ := 1 - z * (1 - z) / p

/-- Affine-log decomposition of the logarithm of one minus the second slope. -/
noncomputable def i4OuterSecondLog (z : ℝ) : List (ℝ × Option I4OuterRoot) :=
  [(log z, none), (log (1 - z), none), (-1, some .zero)]

/-- The six off-diagonal mixed scale terms. -/
inductive I4OuterMixed
  | pz | pc | pd | dp | dz | dc

/-- The first slope in a mixed scale term. -/
noncomputable def I4OuterMixed.left (z p : ℝ) : I4OuterMixed → ℝ
  | .pz | .pc | .pd => p
  | .dp | .dz | .dc => i4OuterSecondSlope z p

/-- The second slope in a mixed scale term. -/
noncomputable def I4OuterMixed.right (z p : ℝ) : I4OuterMixed → ℝ
  | .pz | .dz => z
  | .pc | .dc => 1 - z
  | .pd => i4OuterSecondSlope z p
  | .dp => p

/-- The ordered endpoint arguments and coefficients of the first logarithm. -/
noncomputable def i4OuterMixedData (m : I4OuterMixed) (z : ℝ) :
    I4OuterArg × I4OuterArg × List (ℝ × Option I4OuterRoot) :=
  match m with
  | .pz => (.pzs, .pz, [(1, some .left), (-1, some .zero)])
  | .pc => (.pcs, .pc, [(1, some .right), (-1, some .zero)])
  | .pd => (.pds, .pd, [(1, some .left), (1, some .right), (-2, some .zero)])
  | .dp => (.dps, .dp, [(1, some .left), (1, some .right), (-1, some .prod)])
  | .dz => (.dzs, .dz, [(log (1 - z), none), (1, some .left), (-1, some .prod)])
  | .dc => (.dcs, .dc, [(log z, none), (1, some .right), (-1, some .prod)])

/-- The logarithm of one minus the first slope. -/
noncomputable def i4OuterMixedLog (m : I4OuterMixed) (z : ℝ) :
    List (ℝ × Option I4OuterRoot) :=
  match m with
  | .pz | .pc | .pd => [(1, some .one)]
  | .dp | .dz | .dc => i4OuterSecondLog z

/-- Distribute the mixed endpoint expression into atoms. -/
noncomputable def i4OuterMixedAtoms (m : I4OuterMixed) (z : ℝ) : List (ℝ × I4OuterAtom) :=
  let (s, r, u) := i4OuterMixedData m z
  [(1, .dilog s), (-1, .dilog r)] ++
    i4OuterAtomsScale (-1) (i4OuterLogProduct u (i4OuterMixedLog m z))

theorem i4_outer_slope_gap {z p : ℝ} (hp : p ≠ 0) :
    p - i4OuterSecondSlope z p = (p - z) * (p - (1 - z)) / p := by
  unfold i4OuterSecondSlope
  field_simp
  ring

theorem i4_outer_second_log {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ≠ 0) :
    log (1 - i4OuterSecondSlope z p) = log z + log (1 - z) - log p := by
  rw [i4OuterSecondSlope, sub_sub_cancel,
    log_div (mul_ne_zero hz.1.ne' (sub_ne_zero.mpr hz.2.ne.symm)) hp,
    log_mul hz.1.ne' (sub_ne_zero.mpr hz.2.ne.symm)]

private theorem i4_outer_log_one_sub_div {a b : ℝ} (ha : a ≠ 0) (hab : a ≠ b) :
    log (1 - b / a) = log (a - b) - log a := by
  have he : 1 - b / a = (a - b) / a := by field_simp
  rw [he, log_div (sub_ne_zero.mpr hab) ha]

private theorem i4_outer_log_sub_flip (a b : ℝ) : log (a - b) = log (b - a) := by
  rw [← log_neg_eq_log (a - b), neg_sub]

theorem i4_outer_mixed_atoms_value (m : I4OuterMixed) {z p : ℝ} (hz : z ∈ Ioo 0 1)
    (hp : ∀ a : I4OuterRoot, p ≠ a.value z) :
    i4OuterAtomsValue (i4OuterMixedAtoms m z) z p =
      i4ScaleMixedEndpoint (m.left z p) (m.right z p) := by
  let c := 1 - z
  let K := z * c
  let d := i4OuterSecondSlope z p
  have hp0 : p ≠ 0 := hp .zero
  have hzp : p - z ≠ 0 := sub_ne_zero.mpr (hp .left)
  have hcp : p - c ≠ 0 := sub_ne_zero.mpr (hp .right)
  have hKp : p - K ≠ 0 := sub_ne_zero.mpr (hp .prod)
  have hc : c ≠ 0 := sub_ne_zero.mpr hz.2.ne.symm
  have hz0 : z ≠ 0 := hz.1.ne'
  have he : d = (p - K) / p := by
    change 1 - K / p = _
    field_simp
  have h_dz : d - z = c * (p - z) / p := by
    rw [he]
    dsimp [K, c]
    field_simp
    ring
  have h_dc : d - c = z * (p - c) / p := by
    rw [he]
    dsimp [K, c]
    field_simp
    ring
  have hd0 : d ≠ 0 := he ▸ div_ne_zero hKp hp0
  have hdz : d ≠ z := sub_ne_zero.mp (h_dz ▸ div_ne_zero (mul_ne_zero hc hzp) hp0)
  have hdc : d ≠ c := sub_ne_zero.mp (h_dc ▸ div_ne_zero (mul_ne_zero hz0 hcp) hp0)
  have hpd : p ≠ d := sub_ne_zero.mp
    (i4_outer_slope_gap (z := z) hp0 ▸ div_ne_zero (mul_ne_zero hzp hcp) hp0)
  have Ld : log d = log (p - K) - log p := by rw [he, log_div hKp hp0]
  have Lpd : log (p - d) = log (p - z) + log (p - c) - log p := by
    rw [i4_outer_slope_gap hp0, log_div (mul_ne_zero hzp hcp) hp0, log_mul hzp hcp]
  have Ldz : log (d - z) = log c + log (p - z) - log p := by
    rw [h_dz, log_div (mul_ne_zero hc hzp) hp0, log_mul hc hzp]
  have Ldc : log (d - c) = log z + log (p - c) - log p := by
    rw [h_dc, log_div (mul_ne_zero hz0 hcp) hp0, log_mul hz0 hcp]
  have L1d := i4_outer_second_log hz hp0
  have L1p := i4_outer_log_sub_flip 1 p
  have hpz : p ≠ z := hp .left
  have hpc : p ≠ 1 - z := hp .right
  dsimp only [c, K, d] at hdz hdc hpd hd0 Ld Lpd Ldz Ldc
  cases m <;>
    simp only [i4OuterMixedAtoms, i4OuterMixedData, i4OuterMixedLog,
      i4_outer_atoms_append_value, i4_outer_atoms_scale_value, i4_outer_log_product_value] <;>
    simp only [I4OuterMixed.left, I4OuterMixed.right, i4OuterSecondLog,
      i4OuterAtomsValue, i4OuterLogs, i4_outer_log_atom, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, I4OuterAtom.value, I4OuterRoot.value, i4ScaleMixedEndpoint,
      ite_eq_right hpz, ite_eq_right hpc, ite_eq_right hpd, ite_eq_right hpd.symm,
      ite_eq_right hdz, ite_eq_right hdc, i4_outer_log_one_sub_div hp0 hpz,
      i4_outer_log_one_sub_div hp0 hpc, i4_outer_log_one_sub_div hp0 hpd,
      i4_outer_log_one_sub_div hd0 hpd.symm, i4_outer_log_one_sub_div hd0 hdz,
      i4_outer_log_one_sub_div hd0 hdc, Lpd, Ldz, Ldc, L1d, L1p, Ld, sub_zero] <;>
    try rw [i4_outer_log_sub_flip (i4OuterSecondSlope z p) p, Lpd]
  all_goals
    simp only [i4OuterArgument, i4OuterSecondSlope]
    ring

end QED.ThreeLoopE

end
