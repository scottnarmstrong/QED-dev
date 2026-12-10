/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterAtoms

/-!
# Set (e), master I₄: rational weights in the reciprocal-coordinate sectors

The bounded section has three cases on the half ray. Its width and
logarithmic moment multiply the two pieces of the linear scale value.
The resulting rational weights have at most simple poles.
-/

@[expose] public section

open Set

namespace QED.ThreeLoopE

/-- Sectors with breakpoints `z` and `1-z` at fixed `z < 1/2`. -/
inductive I4OuterSector
  | low | mid | high
  deriving DecidableEq

/-- Weights of the two scale pieces and their section and pole corrections. -/
inductive I4OuterWeightGroup
  | a | b | bZero | bLeft | bRight | bProd | jLeft | jLeftComp | jRight | jRightComp

/-- The length of the bounded section on each sector. -/
noncomputable def i4OuterWidth (j : I4OuterSector) (z p : ℝ) : ℝ :=
  match j with
  | .low => 1
  | .mid => z / p
  | .high => (1 - p) / p

/-- The sector weights before partial fractions. -/
noncomputable def i4OuterWeightRaw (j : I4OuterSector) (g : I4OuterWeightGroup)
    (z p : ℝ) : ℝ :=
  let c := 1 - z
  let K := z * c
  let gap := (p - z) * (p - c) / p
  let w := i4OuterWidth j z p
  let b := 3 * w * p / K ^ 2
  match g with
  | .a => w / (K * gap)
  | .b => b
  | .bZero => b / (1 - p)
  | .bLeft => b * z / (p - z)
  | .bRight => b * c / (p - c)
  | .bProd => -b * (1 - K / p) / gap
  | .jLeft => if j = .low then 0 else -(z / p) / (K * gap)
  | .jLeftComp => if j = .low then 0 else (1 - z / p) / (K * gap)
  | .jRight => if j = .high then -(c / p) / (K * gap) else 0
  | .jRightComp => if j = .high then (1 - c / p) / (K * gap) else 0

/-- Partial fraction coefficients of each rational weight on each sector. -/
noncomputable def i4OuterWeightData (j : I4OuterSector) (g : I4OuterWeightGroup)
    (z : ℝ) : List (ℝ × I4OuterWeight) :=
  let c := 1 - z
  let delta := 1 - 2 * z
  match j, g with
  | .low, .a => [(-1 / (c * delta), .pole .left), (1 / (delta * z), .pole .right)]
  | .low, .b => [(3 / (c ^ 2 * z ^ 2), .poly true)]
  | .low, .bZero => [(-3 / (c ^ 2 * z ^ 2), .pole .one), (-3 / (c ^ 2 * z ^ 2), .poly false)]
  | .low, .bLeft => [(3 / c ^ 2, .pole .left), (3 / (c ^ 2 * z), .poly false)]
  | .low, .bRight => [(3 / z ^ 2, .pole .right), (3 / (c * z ^ 2), .poly false)]
  | .low, .bProd =>
    [(3 * z / (c ^ 2 * delta), .pole .left),
     (-3 * c / (delta * z ^ 2), .pole .right),
     (-3 / (c ^ 2 * z ^ 2), .poly false)]
  | .low, .jLeft => []
  | .low, .jLeftComp => []
  | .low, .jRight => []
  | .low, .jRightComp => []
  | .mid, .a => [(-1 / (c * delta), .pole .left), (1 / (c * delta), .pole .right)]
  | .mid, .b => [(3 / (c ^ 2 * z), .poly false)]
  | .mid, .bZero => [(-3 / (c ^ 2 * z), .pole .one)]
  | .mid, .bLeft => [(3 / c ^ 2, .pole .left)]
  | .mid, .bRight => [(3 / (c * z), .pole .right)]
  | .mid, .bProd => [(3 * z / (c ^ 2 * delta), .pole .left), (-3 / (delta * z), .pole .right)]
  | .mid, .jLeft => [(1 / (c * delta), .pole .left), (-1 / (c * delta), .pole .right)]
  | .mid, .jLeftComp => [(1 / (c * z), .pole .right)]
  | .mid, .jRight => []
  | .mid, .jRightComp => []
  | .high, .a => [(-1 / (delta * z), .pole .left), (1 / (c * delta), .pole .right)]
  | .high, .b => [(-3 / (c ^ 2 * z ^ 2), .poly true), (3 / (c ^ 2 * z ^ 2), .poly false)]
  | .high, .bZero => [(3 / (c ^ 2 * z ^ 2), .poly false)]
  | .high, .bLeft => [(3 / (c * z), .pole .left), (-3 / (c ^ 2 * z), .poly false)]
  | .high, .bRight => [(3 / (c * z), .pole .right), (-3 / (c * z ^ 2), .poly false)]
  | .high, .bProd =>
    [(3 / (c * delta), .pole .left),
     (-3 / (delta * z), .pole .right),
     (3 / (c ^ 2 * z ^ 2), .poly false)]
  | .high, .jLeft => [(1 / (c * delta), .pole .left), (-1 / (c * delta), .pole .right)]
  | .high, .jLeftComp => [(1 / (c * z), .pole .right)]
  | .high, .jRight => [(1 / (delta * z), .pole .left), (-1 / (delta * z), .pole .right)]
  | .high, .jRightComp => [(1 / (c * z), .pole .left)]

/-- Sum of polynomial and simple-pole weights with constant coefficients. -/
noncomputable def i4OuterWeightsValue (ws : List (ℝ × I4OuterWeight)) (z p : ℝ) : ℝ :=
  (ws.map fun (c, w) => c * w.value z p).sum

theorem i4_outer_weight_value (j : I4OuterSector) (g : I4OuterWeightGroup) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1/2)) (hp : ∀ a : I4OuterRoot, p ≠ a.value z) :
    i4OuterWeightsValue (i4OuterWeightData j g z) z p =
      i4OuterWeightRaw j g z p := by
  have hz0 := hz.1.ne'
  have hc : 1 - z ≠ 0 := by linarith [hz.2]
  have hdelta : 1 - 2 * z ≠ 0 := by
    exact (show 0 < 1 - 2 * z by linarith [hz.2]).ne'
  have hdelta' : 1 - z * 2 ≠ 0 := by simpa only [mul_comm z 2] using hdelta
  have hp0 : p ≠ 0 := hp .zero
  have hp1 : 1 - p ≠ 0 := sub_ne_zero.mpr (hp .one).symm
  have h1p : p - 1 ≠ 0 := sub_ne_zero.mpr (hp .one)
  have hzp : p - z ≠ 0 := sub_ne_zero.mpr (hp .left)
  have hcp : p - (1 - z) ≠ 0 := sub_ne_zero.mpr (hp .right)
  cases j <;> cases g <;>
    simp [i4OuterWeightsValue, i4OuterWeightData, i4OuterWeightRaw, i4OuterWidth,
      I4OuterWeight.value, I4OuterRoot.value, i4OuterPolyWeight] <;>
    field_simp [hz0, hc, hdelta, hdelta', hp0, hp1, h1p, hzp, hcp] <;> ring

end QED.ThreeLoopE

end
