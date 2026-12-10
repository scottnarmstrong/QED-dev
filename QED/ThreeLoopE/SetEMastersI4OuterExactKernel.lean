/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactWeights

/-!
# Set (e), master I₄: elementary coefficients of the P1 atoms

The products of constant and affine logarithms in the scale kernel
give explicit lists of atoms. The coefficients in these lists are
evaluated as finite expressions in the positive coordinate.
-/

@[expose] public section

open Real QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

abbrev I4ExactLogList := List (I4ExactFiniteValue × Option I4OuterRoot)
abbrev I4ExactAtomList := List (I4ExactFiniteValue × I4OuterAtom)

/-- Expand a product of two constant-plus-logarithm sums. -/
def i4ExactLogProduct (u v : I4ExactLogList) : I4ExactAtomList :=
  u.flatMap fun p => v.map fun q => (.mul p.1 q.1, i4_outer_log_product_atom p.2 q.2)

/-- Scale all atom coefficients by a rational scalar. -/
def i4ExactAtomsScale (q : ℚ) (u : I4ExactAtomList) : I4ExactAtomList :=
  u.map fun p => (.mul (.constant q) p.1, p.2)

/-- The logarithm of the complement of the second slope. -/
def i4ExactSecondLog : I4ExactLogList :=
  [(.logarithm (i4ExactOuterRoot .left), none), (.logarithm (i4ExactOuterRoot .right), none),
    (.constant (-1), some .zero)]

/-- Checked arguments and coefficients of the mixed terms. -/
def i4ExactMixedData (m : I4OuterMixed) : I4OuterArg × I4OuterArg × I4ExactLogList :=
  let p := I4ExactFiniteValue.constant 1
  let n := I4ExactFiniteValue.constant (-1)
  let Z := I4ExactFiniteValue.logarithm (i4ExactOuterRoot .left)
  let C := I4ExactFiniteValue.logarithm (i4ExactOuterRoot .right)
  match m with
  | .pz => (.pzs, .pz, [(p, some .left), (n, some .zero)])
  | .pc => (.pcs, .pc, [(p, some .right), (n, some .zero)])
  | .pd => (.pds, .pd, [(p, some .left), (p, some .right), (.constant (-2), some .zero)])
  | .dp => (.dps, .dp, [(p, some .left), (p, some .right), (n, some .prod)])
  | .dz => (.dzs, .dz, [(C, none), (p, some .left), (n, some .prod)])
  | .dc => (.dcs, .dc, [(Z, none), (p, some .right), (n, some .prod)])

/-- Expansion of a mixed endpoint expression in the checked atom alphabet. -/
def i4ExactMixedAtoms (m : I4OuterMixed) : I4ExactAtomList :=
  let (s, r, u) := i4ExactMixedData m
  let l := match m with
    | .pz | .pc | .pd => [(.constant 1, some .one)]
    | .dp | .dz | .dc => i4ExactSecondLog
  [(.constant 1, .dilog s), (.constant (-1), .dilog r)] ++
    i4ExactAtomsScale (-1) (i4ExactLogProduct u l)

/-- The atom blocks paired with the checked partial-fraction weights. -/
def i4ExactKernelAtoms (g : I4OuterWeightGroup) : I4ExactAtomList :=
  let p := I4ExactFiniteValue.constant 1
  let n := I4ExactFiniteValue.constant (-1)
  let Z := I4ExactFiniteValue.logarithm (i4ExactOuterRoot .left)
  let C := I4ExactFiniteValue.logarithm (i4ExactOuterRoot .right)
  let DZ := I4ExactFiniteValue.dilogarithm (i4ExactOuterRoot .left)
  let DC := I4ExactFiniteValue.dilogarithm (i4ExactOuterRoot .right)
  let ld := i4ExactSecondLog
  let L := ld ++ [(n, some .one)]
  let E := i4ExactMixedAtoms
  match g with
  | .a =>
    [(.constant (-2), .dilog .p), (.constant 2, .dilog .d),
      (.constant (-(1/2)), .logProduct .one .one)] ++
    i4ExactAtomsScale 2 (i4ExactLogProduct ((.constant 3, none) :: ld) L) ++
    i4ExactAtomsScale (-1) (E .dp) ++
    i4ExactAtomsScale (-3) (E .pz ++ E .pc ++ i4ExactAtomsScale (-1) (E .pd)) ++
    i4ExactAtomsScale 3 (E .dz ++ E .dc ++
      i4ExactAtomsScale (1/2) (i4ExactLogProduct ld ld))
  | .b => [(.sub (.sub (.constant 0) DZ) DC, .unit), (p, .dilog .d)] ++
    E .pz ++ E .pc ++ i4ExactAtomsScale (-1) (E .pd)
  | .bZero => [(p, .log .zero)]
  | .bLeft => [(C, .unit), (n, .log .one)]
  | .bRight => [(Z, .unit), (n, .log .one)]
  | .bProd => L.map fun q => (q.1, i4_outer_log_atom q.2)
  | .jLeft => i4ExactLogProduct [(Z, none), (n, some .zero)] L
  | .jLeftComp => i4ExactLogProduct [(p, some .left), (n, some .zero)] L
  | .jRight => i4ExactLogProduct [(C, none), (n, some .zero)] L
  | .jRightComp => i4ExactLogProduct [(p, some .right), (n, some .zero)] L

private theorem i4_exact_lower_ray_lt_one {y : ℝ} (hy : 0 < y) : y / (1 + 2 * y) < 1 := by
  apply (div_lt_iff₀ (by positivity)).2
  linarith

theorem i4_exact_kernel_atoms_sound {y : ℝ} (hy : 0 < y) (g : I4OuterWeightGroup) :
    ((i4ExactKernelAtoms g).map fun q => (q.1.value y, q.2)) =
      i4OuterKernelAtoms g (y / (1 + 2 * y)) := by
  have hL : y / (1 + 2 * y) < 1 := i4_exact_lower_ray_lt_one hy
  have hR : 1 - y / (1 + 2 * y) < 1 := sub_lt_self 1 (by positivity)
  cases g <;> simp [i4ExactKernelAtoms, i4ExactAtomsScale, i4ExactLogProduct, i4ExactMixedAtoms,
    i4ExactMixedData, i4ExactSecondLog, i4OuterKernelAtoms, i4OuterAtomsScale, i4OuterLogProduct,
    i4OuterMixedAtoms, i4OuterMixedData, i4OuterMixedLog, i4OuterSecondLog, i4OuterLogs,
    I4ExactFiniteValue.value, I4ExactFiniteValue.constant, i4_exact_rational_value_constant,
    i4_exact_outer_root_value hy, I4OuterRoot.value, i4RealDilog, hL, hR]

end QED.ThreeLoopE

end
