/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFactors

/-!
# Set (e), master I₄: the linear dilogarithm alphabet

Each dilogarithm argument and its complement factor over the same five
roots in the reciprocal coordinate.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- The nonconstant dilogarithm arguments of the scale endpoint expression. -/
inductive I4OuterArg
  | p | d | dp | dps | pz | pzs | dz | dzs | pc | pcs | dc | dcs | pd | pds

/-- The endpoint arguments before factoring. The suffix `s` includes the affine scale. -/
noncomputable def i4OuterArgument (a : I4OuterArg) (z p : ℝ) : ℝ :=
  let c := 1 - z
  let d := 1 - z * c / p
  match a with
  | .p => p
  | .d => d
  | .dp => p / (p - d)
  | .dps => p / (p - d) * (1 - d)
  | .pz => z / (z - p)
  | .pzs => z / (z - p) * (1 - p)
  | .dz => z / (z - d)
  | .dzs => z / (z - d) * (1 - d)
  | .pc => c / (c - p)
  | .pcs => c / (c - p) * (1 - p)
  | .dc => c / (c - d)
  | .dcs => c / (c - d) * (1 - d)
  | .pd => d / (d - p)
  | .pds => d / (d - p) * (1 - p)

/-- The coefficient and affine factors of the argument. -/
noncomputable def i4OuterArgData (a : I4OuterArg) (z : ℝ) : ℝ × List (ℤ × ℝ) :=
  let c := 1 - z
  let K := z * c
  match a with
  | .p => (1, [(1, 0)])
  | .d => (1, [(-1, 0), (1, K)])
  | .dp => (1, [(2, 0), (-1, z), (-1, c)])
  | .dps => (K, [(1, 0), (-1, z), (-1, c)])
  | .pz => (-z, [(-1, z)])
  | .pzs => (z, [(-1, z), (1, 1)])
  | .dz => (-z / c, [(1, 0), (-1, z)])
  | .dzs => (-(z ^ 2), [(-1, z)])
  | .pc => (-c, [(-1, c)])
  | .pcs => (c, [(-1, c), (1, 1)])
  | .dc => (-c / z, [(1, 0), (-1, c)])
  | .dcs => (-(c ^ 2), [(-1, c)])
  | .pd => (-1, [(-1, z), (-1, c), (1, K)])
  | .pds => (1, [(-1, z), (-1, c), (1, 1), (1, K)])

/-- The coefficient and affine factors of the complement. -/
noncomputable def i4OuterCompData (a : I4OuterArg) (z : ℝ) : ℝ × List (ℤ × ℝ) :=
  let c := 1 - z
  let K := z * c
  match a with
  | .p => (-1, [(1, 1)])
  | .d => (K, [(-1, 0)])
  | .dp => (-1, [(-1, z), (-1, c), (1, K)])
  | .dps => (1, [(-1, z), (-1, c), (1, 1), (1, K)])
  | .pz => (1, [(1, 0), (-1, z)])
  | .pzs => (c, [(1, 0), (-1, z)])
  | .dz => (1 / c, [(-1, z), (1, K)])
  | .dzs => (1, [(-1, z), (1, K)])
  | .pc => (1, [(1, 0), (-1, c)])
  | .pcs => (z, [(1, 0), (-1, c)])
  | .dc => (1 / z, [(-1, c), (1, K)])
  | .dcs => (1, [(-1, c), (1, K)])
  | .pd => (1, [(2, 0), (-1, z), (-1, c)])
  | .pds => (K, [(1, 0), (-1, z), (-1, c)])

private theorem i4_outer_slope_subs {z p : ℝ} (hp : p ≠ 0) :
    let d := 1 - z * (1 - z) / p
    p - d = (p - z) * (p - (1 - z)) / p ∧
    d - p = -((p - z) * (p - (1 - z))) / p ∧
    z - d = -(1 - z) * (p - z) / p ∧
    (1 - z) - d = -z * (p - (1 - z)) / p := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem i4_outer_argument_eq (a : I4OuterArg) {z p : ℝ}
    (hp : p ≠ 0) (hz : z ≠ 0) (hc : 1 - z ≠ 0)
    (hpz : p ≠ z) (hpc : p ≠ 1 - z) :
    i4OuterArgument a z p = i4OuterFactor (i4OuterArgData a z).1 (i4OuterArgData a z).2 p := by
  obtain ⟨hpd, hdp, hzd, hcd⟩ := i4_outer_slope_subs (z := z) hp
  have hzp := sub_ne_zero.mpr hpz.symm
  have hcp := sub_ne_zero.mpr hpc.symm
  cases a <;>
    simp only [i4OuterArgument, i4OuterArgData, i4OuterFactor, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, zpow_neg, zpow_one, hpd, hdp, hzd, hcd] <;>
    field_simp [hp, hz, hc, sub_ne_zero.mpr hpz, sub_ne_zero.mpr hpc,
      hzp, hcp] <;> ring

theorem i4_outer_complement_eq (a : I4OuterArg) {z p : ℝ}
    (hp : p ≠ 0) (hz : z ≠ 0) (hc : 1 - z ≠ 0)
    (hpz : p ≠ z) (hpc : p ≠ 1 - z) :
    1 - i4OuterArgument a z p =
      i4OuterFactor (i4OuterCompData a z).1 (i4OuterCompData a z).2 p := by
  obtain ⟨hpd, hdp, hzd, hcd⟩ := i4_outer_slope_subs (z := z) hp
  have hzp := sub_ne_zero.mpr hpz.symm
  have hcp := sub_ne_zero.mpr hpc.symm
  cases a <;>
    simp only [i4OuterArgument, i4OuterCompData, i4OuterFactor, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, zpow_neg, zpow_one, hpd, hdp, hzd, hcd] <;>
    field_simp [hp, hz, hc, sub_ne_zero.mpr hpz, sub_ne_zero.mpr hpc,
      hzp, hcp] <;> ring

private theorem i4_outer_argument_data_ne (a : I4OuterArg) {z : ℝ} (hz : z ≠ 0)
    (hc : 1 - z ≠ 0) : (i4OuterArgData a z).1 ≠ 0 ∧ (i4OuterCompData a z).1 ≠ 0 := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hc).symm
  cases a <;> simp [i4OuterArgData, i4OuterCompData, hz, hc, hz1]

private theorem i4_outer_no_poles (a : I4OuterArg) {z p : ℝ}
    (hp : p ≠ 0) (hp1 : p ≠ 1) (hpz : p ≠ z) (hpc : p ≠ 1 - z)
    (hpK : p ≠ z * (1 - z)) :
    (∀ q ∈ (i4OuterArgData a z).2, p ≠ q.2) ∧
    (∀ q ∈ (i4OuterCompData a z).2, p ≠ q.2) := by
  cases a <;> simp [i4OuterArgData, i4OuterCompData, hp, hp1, hpz, hpc, hpK]

private theorem i4_outer_cast_no_poles {u : List (ℤ × ℝ)} {t : ℝ}
    (hu : ∀ q ∈ u, t ≠ q.2) : ∀ r ∈ i4OuterFactorPowers u, t ≠ r.2 := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  exact hu q hq

theorem i4_outer_argument_calculus (a : I4OuterArg) {z p : ℝ}
    (hp : p ≠ 0) (hp1 : p ≠ 1) (hz : z ≠ 0) (hc : 1 - z ≠ 0)
    (hpz : p ≠ z) (hpc : p ≠ 1 - z) (hpK : p ≠ z * (1 - z)) :
    let R := i4OuterArgument a z
    let u := i4OuterFactorPowers (i4OuterArgData a z).2
    let v := i4OuterFactorPowers (i4OuterCompData a z).2
    let C := Real.log (i4OuterCompData a z).1
    HasDerivAt R (R p * i4OuterPoleSum u p) p ∧ R p ≠ 0 ∧ R p ≠ 1 ∧
    (∀ q ∈ u, p ≠ q.2) ∧ (∀ q ∈ v, p ≠ q.2) ∧ Real.log (1 - R p) = i4OuterLogSum C v p := by
  obtain ⟨hu, hv⟩ := i4_outer_no_poles a hp hp1 hpz hpc hpK
  obtain ⟨ha, hb⟩ := i4_outer_argument_data_ne a hz hc
  have he := i4_outer_argument_eq a hp hz hc hpz hpc
  have hf := i4_outer_complement_eq a hp hz hc hpz hpc
  dsimp only
  refine ⟨?_, ?_, ?_, i4_outer_cast_no_poles hu, i4_outer_cast_no_poles hv, ?_⟩
  · rw [he]
    refine (i4_hasDerivAt_outer_factor hu).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hp, isOpen_ne.mem_nhds hpz, isOpen_ne.mem_nhds hpc]
      with s hs hsz hsc
    exact i4_outer_argument_eq a hs hz hc hsz hsc
  · rw [he]
    exact i4_outer_factor_ne_zero ha hu
  · exact (sub_ne_zero.mp (hf ▸ i4_outer_factor_ne_zero hb hv)).symm
  · rw [hf]
    exact i4_log_outer_factor hb hv

end QED.ThreeLoopE

end
