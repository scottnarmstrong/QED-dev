/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterMixed

/-!
# Set (e), master I₄: the linear reciprocal-coordinate primitive

Each of the three section cases has an explicit primitive in the
reciprocal coordinate away from the five affine roots. The mixed scale
terms and rational weights give a finite sum of primitive terms.
-/

@[expose] public section

open Set Real QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

private theorem i4_outer_half_ray {z : ℝ} (hz : z ∈ Ioo 0 (1/2)) : z ∈ Ioo 0 1 :=
  ⟨hz.1, hz.2.trans (by norm_num)⟩

/-- The ten atom blocks paired with the rational weights of the linear scale value. -/
noncomputable def i4OuterKernelAtoms (g : I4OuterWeightGroup) (z : ℝ) :
    List (ℝ × I4OuterAtom) :=
  let c := 1 - z
  let ld := i4OuterSecondLog z
  let L := ld ++ [(-1, some .one)]
  let E := fun m => i4OuterMixedAtoms m z
  match g with
  | .a =>
    [(-2, .dilog .p), (2, .dilog .d), (-(1/2), .logProduct .one .one)] ++
    i4OuterAtomsScale 2 (i4OuterLogProduct ((3, none) :: ld) L) ++
    i4OuterAtomsScale (-1) (E .dp) ++
    i4OuterAtomsScale (-3) (E .pz ++ E .pc ++ i4OuterAtomsScale (-1) (E .pd)) ++
    i4OuterAtomsScale 3 (E .dz ++ E .dc ++
      i4OuterAtomsScale (1/2) (i4OuterLogProduct ld ld))
  | .b =>
    [(-dilogI z - dilogI c, .unit), (1, .dilog .d)] ++ E .pz ++ E .pc ++
      i4OuterAtomsScale (-1) (E .pd)
  | .bZero => [(1, .log .zero)]
  | .bLeft => [(log c, .unit), (-1, .log .one)]
  | .bRight => [(log z, .unit), (-1, .log .one)]
  | .bProd => i4OuterLogs L
  | .jLeft => i4OuterLogProduct [(log z, none), (-1, some .zero)] L
  | .jLeftComp => i4OuterLogProduct [(1, some .left), (-1, some .zero)] L
  | .jRight => i4OuterLogProduct [(log c, none), (-1, some .zero)] L
  | .jRightComp => i4OuterLogProduct [(1, some .right), (-1, some .zero)] L

private theorem i4_outer_mixed_diag (a : ℝ) :
    i4ScaleMixedEndpoint a a = -log (1 - a) ^ 2 / 2 := by
  simp [i4ScaleMixedEndpoint]

private theorem i4_outer_kernel_atoms_value (g : I4OuterWeightGroup)
    {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : ∀ a : I4OuterRoot, p ≠ a.value z)
    (hpin : p ∈ Ioo 0 1) :
    let c := 1 - z
    let d := i4OuterSecondSlope z p
    let ld := log (1 - d)
    let lp := log (1 - p)
    let L := ld - lp
    let E := i4ScaleMixedEndpoint
    let U := E p z + E p c - E p d
    let V := E d z + E d c - E d d
    i4OuterAtomsValue (i4OuterKernelAtoms g z) z p =
      match g with
      | .a => -2 * (dilogI p - dilogI d) + (2 * ld + 6) * L + E p p - E d p - 3 * (U - V)
      | .b => -dilogI z - dilogI c + dilogI d + U
      | .bZero => log p
      | .bLeft => log c - lp
      | .bRight => log z - lp
      | .bProd => L
      | .jLeft => (log z - log p) * L
      | .jLeftComp => (log (p - z) - log p) * L
      | .jRight => (log c - log p) * L
      | .jRightComp => (log (p - c) - log p) * L := by
  have hd : i4OuterSecondSlope z p < 1 := by
    unfold i4OuterSecondSlope
    exact sub_lt_self _ (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hpin.1)
  have he : log (1 - p) = log (p - 1) := by
    rw [← log_neg_eq_log (1 - p), neg_sub]
  have hD₁ : i4RealDilog (i4OuterArgument .p z p) = dilogI p := by
    simp [i4OuterArgument, i4RealDilog, hpin.2]
  have hD₂ : i4RealDilog (i4OuterArgument .d z p) = dilogI (i4OuterSecondSlope z p) := by
    change i4RealDilog (i4OuterSecondSlope z p) = _
    simp [i4RealDilog, hd]
  have hld := i4_outer_second_log hz (hp .zero)
  dsimp only
  cases g <;>
    simp only [i4OuterKernelAtoms, i4_outer_atoms_append_value, i4_outer_atoms_scale_value,
      i4_outer_log_product_value, i4_outer_mixed_atoms_value _ hz hp, I4OuterMixed.left,
      I4OuterMixed.right] <;>
    simp only [i4OuterSecondLog, i4OuterAtomsValue, i4OuterLogs, i4_outer_log_atom,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, I4OuterAtom.value, I4OuterRoot.value,
      hD₁, hD₂, hld, he, i4_outer_mixed_diag, sub_zero] <;> ring

/-- Partial fraction primitive of the P1 scale value on one sector. -/
noncomputable def i4P1OuterTerms (j : I4OuterSector) (z : ℝ) :
    List (ℝ × I4OuterWeight × I4OuterAtom) :=
  let terms := fun g => i4OuterCross (i4OuterWeightData j g z) (i4OuterKernelAtoms g z)
  terms .a ++ terms .b ++ terms .bZero ++ terms .bLeft ++ terms .bRight ++ terms .bProd ++
    terms .jLeft ++ terms .jLeftComp ++ terms .jRight ++ terms .jRightComp

/-- Explicit primitive in the reciprocal coordinate, with the ray fixed. -/
noncomputable def i4P1OuterPrim (j : I4OuterSector) (z p : ℝ) : ℝ :=
  i4OuterTermsPrim (i4P1OuterTerms j z) z p

private theorem i4_p1_outer_terms_value (j : I4OuterSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1/2)) (hj : p ∈ i4OuterSectorSet j z)
    (hp : ∀ a : I4OuterRoot, p ≠ a.value z) :
    i4OuterTermsValue (i4P1OuterTerms j z) z p = i4P1ScaleValue z p := by
  have hpin := i4_outer_sector_mem_unit j hz hj
  have hzu := i4_outer_half_ray hz
  have hs := i4_outer_section_data j hz hj
  obtain ⟨hw, hjlog⟩ := hs
  rw [i4P1_scale_endpoint_core_eq hzu hpin (hp .left) (hp .right) (hp .prod)]
  simp only [i4P1OuterTerms, i4_outer_terms_append_value, i4_outer_cross_value,
    i4_outer_weight_value _ _ hz hp, i4_outer_kernel_atoms_value _ hzu hp hpin]
  unfold i4P1ScaleEndpointCore
  dsimp only
  let c := 1 - z
  let K := z * c
  let d := i4OuterSecondSlope z p
  let gap := p - d
  let w := i4OuterWidth j z p
  let L := log (1 - d) - log (1 - p)
  let U := i4ScaleMixedEndpoint p z + i4ScaleMixedEndpoint p c - i4ScaleMixedEndpoint p d
  let V := i4ScaleMixedEndpoint d z + i4ScaleMixedEndpoint d c - i4ScaleMixedEndpoint d d
  let A := -2 * (dilogI p - dilogI d) + (2 * log (1 - d) + 4) * L +
    i4ScaleMixedEndpoint p p - i4ScaleMixedEndpoint d p - 3 * (U - V)
  let B := -dilogI z - dilogI c + dilogI d + U
  have he : log (K / p) = log (1 - d) := by
    change _ = log (1 - (1 - K / p))
    rw [sub_sub_cancel]
  have hc : log (1 - c) = log z := by dsimp [c]; rw [sub_sub_cancel]
  change _ = K⁻¹ * ((min 1 (z / p) - max 0 (1 - c / p)) *
    (-2 * (dilogI p - dilogI d) + (2 * log (K / p) + 4) * L +
      i4ScaleMixedEndpoint p p - i4ScaleMixedEndpoint d p - 3 * (U - V)) / gap +
    (3 * (min 1 (z / p) - max 0 (1 - c / p)) * p / K) *
      (B + log p / (1 - p) + z * (log c - log (1 - p)) / (p - z) +
        c * (log (1 - c) - log (1 - p)) / (p - c) - d * L / gap) -
    i4P2SectionLog (max 0 (1 - c / p)) (min 1 (z / p)) * L / gap)
  rw [he, hc, hw, hjlog]
  change _ = K⁻¹ * (w * A / gap +
    (3 * w * p / K) * (B + log p / (1 - p) + z * (log c - log (1 - p)) / (p - z) +
      c * (log z - log (1 - p)) / (p - c) - d * L / gap) -
    (-2 * w + (if j = .low then 0 else i4OuterSectionAdjust z p) +
      (if j = .high then i4OuterSectionAdjust c p else 0)) * L / gap)
  have hgap := i4_outer_slope_gap (z := z) (hp .zero)
  simp only [i4OuterWeightRaw, ← hgap]
  change w / (K * gap) *
    (-2 * (dilogI p - dilogI d) + (2 * log (1 - d) + 6) * L +
      i4ScaleMixedEndpoint p p - i4ScaleMixedEndpoint d p - 3 * (U - V)) +
    (3 * w * p / K^2) * B +
    (3 * w * p / K^2 / (1 - p)) * log p +
    (3 * w * p / K^2 * z / (p - z)) * (log c - log (1 - p)) +
    (3 * w * p / K^2 * c / (p - c)) * (log z - log (1 - p)) +
    (-(3 * w * p / K^2) * d / gap) * L +
    (if j = .low then 0 else -(z / p) / (K * gap)) * ((log z - log p) * L) +
    (if j = .low then 0 else (1 - z / p) / (K * gap)) * ((log (p - z) - log p) * L) +
    (if j = .high then -(c / p) / (K * gap) else 0) * ((log c - log p) * L) +
    (if j = .high then (1 - c / p) / (K * gap) else 0) * ((log (p - c) - log p) * L) = _
  dsimp only [A, i4OuterSectionAdjust]
  cases j <;> simp only [reduceCtorEq, ite_false, ite_true] <;>
    simp only [div_eq_mul_inv, mul_inv_rev] <;> ring_nf

theorem i4_hasDerivAt_p1_outer_prim (j : I4OuterSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1/2)) (hj : p ∈ i4OuterSectorSet j z)
    (hp : ∀ a : I4OuterRoot, p ≠ a.value z) :
    HasDerivAt (i4P1OuterPrim j z) (i4P1ScaleValue z p) p := by
  rw [← i4_p1_outer_terms_value j hz hj hp]
  exact i4_hasDerivAt_outer_terms (i4P1OuterTerms j z) (i4_outer_half_ray hz) hp

end QED.ThreeLoopE

end
