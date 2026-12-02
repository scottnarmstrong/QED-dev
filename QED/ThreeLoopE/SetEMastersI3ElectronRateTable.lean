/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3ElectronLogForms

/-!
# Logarithmic coefficient tables for the three electron poles

The tables encode the differentiated grouped coefficients before applying
the product-of-logarithms primitive.
-/

public section

open Set QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The derivative table of the grouped coefficient at zero. -/
@[expose] noncomputable def i3eElectronPTable (x e : ℝ) :
    List (I3eElectronLetter × I3eElectronLogExpr) :=
  let L := i3eElectronRatioExpr x e
  let J := i3eElectronEndExpr x e
  let Q := (((((J .a).add ((J .b).scale (-1))).add ((J .c).scale (-1))).add (J .d)).add
    (L .b)).add ((L .d).scale (-1))
  let C := (((J .a).scale (-4)).add ((J .c).scale 4)).add ((J .d).scale (-1))
  [(.zero, (L .a).add ((L .c).scale (-1))),
    (.plusQ, Q),
    (.minusP, (L .d).add ((L .c).scale (-1))),
    (.mass, (((J .a).scale 3).add (J .b)).add ((J .c).scale (-3))),
    (.left, C), (.right, C)]

/-- The derivative table of the grouped coefficient at -q. -/
@[expose] noncomputable def i3eElectronQTable (x e : ℝ) :
    List (I3eElectronLetter × I3eElectronLogExpr) :=
  let c := x * (1 - x)
  let k := c / (c + e)
  let L := i3eElectronRatioExpr x e
  let J := i3eElectronEndExpr x e
  let A := i3eElectronBoundaryLogExpr
  let B := i3eElectronBoundaryFactorExpr x e
  let V := (((L .b).scale (-2)).add ((L .d).scale 2)).add (A.scale (-2 * k))
  let T := ((((J .b).scale 4).add ((J .d).scale (-3))).add (A.scale (2 * k))).add
    (B.scale (-k))
  let S := (A.scale (2 * k)).add (B.scale k)
  [(.plusQ, V), (.plusE, T), (.mass, (A.add B).scale (-k)), (.left, S), (.right, S)]

/-- The derivative table of the grouped coefficient at p. -/
@[expose] noncomputable def i3eElectronRTable (x e : ℝ) :
    List (I3eElectronLetter × I3eElectronLogExpr) :=
  let L := i3eElectronRatioExpr x e
  let J := i3eElectronEndExpr x e
  let V := (((((J .a).scale 4).add ((J .c).scale (-4))).add (J .d)).add
    ((L .b).scale (-4))).add ((L .d).scale 4)
  let C := (((J .a).scale (-4)).add ((J .c).scale 4)).add ((J .d).scale (-1))
  [(.zero, ((L .a).scale 4).add ((L .c).scale (-4))),
    (.plusQ, V),
    (.minusP, ((L .c).scale 2).add ((L .d).scale (-2))),
    (.left, C), (.right, C),
    (.plusE, ((J .b).scale 4).add ((J .d).scale (-3)))]

/-- The derivative of the first grouped coefficient is its logarithmic table. -/
theorem hasDerivAt_i3eElectronGroupP_table {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) :
    HasDerivAt (fun y => i3eElectronGroupP (x * (1 - x)) e y)
      (i3eElectronLogRate (i3eElectronPTable x e) x e f) f := by
  refine (hasDerivAt_i3eElectronGroupP hx he hf hne).congr_deriv ?_
  simp only [i3eElectronLogRate, i3eElectronPTable, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, I3eElectronLogExpr.value_add, I3eElectronLogExpr.value_scale,
    i3eElectronEndExpr_value hx he hf, i3eElectronRatioExpr_value hx he hf, i3eElectronOffset,
    ← sub_eq_add_neg, add_zero, i3eElectronColumnRate, div_eq_mul_inv]
  ring

/-- The derivative of the second grouped coefficient is its logarithmic table. -/
theorem hasDerivAt_i3eElectronGroupQ_table {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) :
    HasDerivAt (fun y => i3eElectronGroupQ (x * (1 - x)) e y)
      (i3eElectronLogRate (i3eElectronQTable x e) x e f) f := by
  refine (hasDerivAt_i3eElectronGroupQ hx he hf hne).congr_deriv ?_
  simp only [i3eElectronLogRate, i3eElectronQTable, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, I3eElectronLogExpr.value_add, I3eElectronLogExpr.value_scale,
    i3eElectronEndExpr_value hx he hf, i3eElectronRatioExpr_value hx he hf,
    i3eElectronBoundaryLogExpr_value hx hf, i3eElectronBoundaryFactorExpr_value hx he hf,
    i3eElectronOffset, add_zero, i3eElectronColumnRate, div_eq_mul_inv]
  ring

/-- The derivative of the third grouped coefficient is its logarithmic table. -/
theorem hasDerivAt_i3eElectronGroupR_table {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) :
    HasDerivAt (fun y => i3eElectronGroupR (x * (1 - x)) e y)
      (i3eElectronLogRate (i3eElectronRTable x e) x e f) f := by
  refine (hasDerivAt_i3eElectronGroupR hx he hf hne).congr_deriv ?_
  simp only [i3eElectronLogRate, i3eElectronRTable, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, I3eElectronLogExpr.value_add, I3eElectronLogExpr.value_scale,
    i3eElectronEndExpr_value hx he hf, i3eElectronRatioExpr_value hx he hf, i3eElectronOffset,
    ← sub_eq_add_neg, add_zero, i3eElectronColumnRate, div_eq_mul_inv]
  ring

end QED.ThreeLoopE
