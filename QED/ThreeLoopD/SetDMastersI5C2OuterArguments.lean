/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterFactors

/-!
# Factored arguments in the triangle moments

The varying polylogarithm arguments and their signed complements
factor over the positive outer factors. Reciprocal arguments use
the inversion identities from `QED/ThreeLoopD/SetDMastersI5C2TriInv.lean`.
-/

public section

open Set Filter Topology

namespace QED.ThreeLoopD

/-- Distinct varying arguments used directly, with negative arguments stored by magnitude. -/
inductive I5C2OuterArgument
  | cut | oneSubCut | z | zTop | w | r | cutRatio | invWRatio
  deriving DecidableEq

namespace I5C2OuterArgument

open I5C2OuterFactor

/-- The factor list for the positive argument magnitude. -/
@[expose] def argFactors : I5C2OuterArgument → List (I5C2OuterFactor × ℤ)
  | .cut       => [(.p, 1), (.v, 3), (.n, 1), (.d, -1)]
  | .oneSubCut => [(.oneSubV, 1), (.b, 1), (.ell, 1), (.d, -1)]
  | .z         => [(.d, 1), (.ell, -1)]
  | .zTop      => [(.p, 1), (.v, 2), (.ell, -1)]
  | .w         => [(.oneSubV, 1), (.b, 1)]
  | .r         => [(.p, 1), (.v, 2)]
  | .cutRatio  => [(.v, 1), (.n, 1), (.d, -1)]
  | .invWRatio => [(.p, 1), (.v, 2), (.oneSubV, -1), (.b, -1)]

/-- The factor list for one minus the signed argument. -/
@[expose] def complementFactors : I5C2OuterArgument → List (I5C2OuterFactor × ℤ)
  | .cut       => argFactors .oneSubCut
  | .oneSubCut => argFactors .cut
  | .z         => [(.v, 1), (.n, 1), (.ell, -1)]
  | .zTop      => [(.ell, -1)]
  | .w         => [(.v, 1), (.n, 1)]
  | .r         => [(.ell, 1)]
  | .cutRatio  => [(.ell, 1), (.d, -1)]
  | .invWRatio => [(.d, 1), (.oneSubV, -1), (.b, -1)]

/-- True for arguments evaluated by the negative-argument continuation. -/
@[expose] def negative : I5C2OuterArgument → Bool
  | .r | .cutRatio | .invWRatio => true
  | _ => false

/-- The argument magnitude as a rational function. -/
@[expose] noncomputable def arg (s v : ℝ) : I5C2OuterArgument → ℝ
  | .cut => s ^ 2 * v ^ 3 * (1 - s ^ 2 + s ^ 2 * v) / (1 - v + s ^ 2 * v)
  | .oneSubCut => 1 - s ^ 2 * v ^ 3 * (1 - s ^ 2 + s ^ 2 * v) / (1 - v + s ^ 2 * v)
  | .z => (1 - v + s ^ 2 * v) / (1 + s ^ 2 * v ^ 2)
  | .zTop => s ^ 2 * v ^ 2 / (1 + s ^ 2 * v ^ 2)
  | .w => (1 - v) * (1 + s ^ 2 * v)
  | .r => s ^ 2 * v ^ 2
  | .cutRatio => v * (1 - s ^ 2 + s ^ 2 * v) / (1 - v + s ^ 2 * v)
  | .invWRatio => s ^ 2 * v ^ 2 / ((1 - v) * (1 + s ^ 2 * v))

/-- The limit of the magnitude at the outer base. -/
@[expose] def base : I5C2OuterArgument → ℝ
  | .oneSubCut | .z | .w => 1
  | _ => 0

theorem arg_eq_factorProduct {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterArgument) : arg s v a = factorProduct s v (argFactors a) := by
  have hd : 1 - v + s ^ 2 * v ≠ 0 := (value_pos hs hv .d).ne'
  change 1 - v + s ^ 2 * v ≠ 0 at hd
  cases a <;> norm_num [arg, argFactors, factorProduct, value, div_eq_mul_inv]
  all_goals field_simp [hd]
  ring

theorem complement_eq_factorProduct {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterArgument) :
    (if negative a then 1 + arg s v a else 1 - arg s v a) =
      factorProduct s v (complementFactors a) := by
  have hd := (value_pos hs hv .d).ne'
  have hb := (value_pos hs hv .b).ne'
  have hL := (value_pos hs hv .ell).ne'
  have hw := (value_pos hs hv .oneSubV).ne'
  simp only [value] at hd hb hL hw
  cases a <;>
    norm_num [arg, negative, complementFactors, argFactors, factorProduct, value, div_eq_mul_inv]
  all_goals field_simp [hd, hb, hL, hw]
  all_goals ring_nf
  case cutRatio =>
    have hd' : 1 - v + v * s ^ 2 ≠ 0 := by simpa only [mul_comm v] using hd
    field_simp [hd']
    ring

theorem arg_pos {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterArgument) : 0 < arg s v a := by
  rw [arg_eq_factorProduct hs hv]
  exact factorProduct_pos hs hv _

theorem arg_mem_Ioo {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    {a : I5C2OuterArgument} (ha : negative a = false) : arg s v a ∈ Ioo 0 1 := by
  refine ⟨arg_pos hs hv a, sub_pos.mp ?_⟩
  have he := complement_eq_factorProduct hs hv a
  simpa only [ha, Bool.false_eq_true, ite_false, ← he] using
    factorProduct_pos hs hv (complementFactors a)

theorem tendsto_arg_zero (s : ℝ) (a : I5C2OuterArgument) :
    Tendsto (fun v => arg s v a) (𝓝[>] 0) (𝓝 (base a)) := by
  have hc : ContinuousAt (fun v => arg s v a) 0 := by
    cases a <;> simp only [arg] <;> fun_prop (discharger := norm_num)
  have he : arg s 0 a = base a := by cases a <;> simp [arg, base]
  rw [← he]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

end I5C2OuterArgument

end QED.ThreeLoopD
