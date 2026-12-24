/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cValUnit
public import QED.ThreeLoopE.SetEF3cI10

/-!
# The values of `f3cI7` at the labels of the relation of `I₇`

The undotted and dotted `I₇` are line values of the six-line data (`f3cIsLineValue_f3cI7`,
`f3cIsLineValue_f3cI7_dot`). At the labels of `I₁₀`, `I₁₆`, `I₁₄`, `I₁₂`, `I₁₈` the value is the
Euclidean integral over a face of the six lines (`F3cIsUnitValue`), with the polynomial in the
parameters in which the master is identified. The direction of convergence comes from a checked
integer certificate.
-/

public section

open Complex QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.F3cJet QED.ThreeLoopE.SetECert QED.DimReg.ThreeLoop QED.ThreeLoopD
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-! ### The six-line values -/

/-- The value of `I₇` for `f3cI7`. -/
theorem f3cIsLineValue_f3cI7_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsLineValue i7SixLine false f3cI7 f3cLRI7 ε := by
  obtain ⟨v, hv, he⟩ :=
    f3cVal_exists_lineValue_of_irr f3cJet7 f3cTab7 rfl (G := i7SixLine.G) rfl f3cLRI7
    f3cLRI7 (by decide +kernel) (by decide +kernel) (fun _ => 1) (by decide +kernel)
    (fun _ => le_rfl) i7LPWeight 2 (by norm_num) i7SixLine.eventually_integrableOn_line hd
  refine f3cIsLineValue_I7 (v := v) ?_ ?_
  · rw [show i7FacePoly = fun x => i7SixLine.G.eval x from funext fun x => (i7LPPoly_eval x).symm]
    exact hv
  · exact he.trans (by
      simp only [Fin.sum_univ_six, Fin.prod_univ_six]
      norm_num [Gamma_one]
      exact Or.inl (div_eq_mul_inv _ _).symm)

theorem f3cIsLineValue_f3cI7 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsLineValue i7SixLine false f3cI7 f3cLRI7 ε :=
  f3cIsLineValue_f3cI7_of_irr (irr_four_sub_two_mul him)

/-- The value of the dotted `I₇` for `f3cI7`. -/
theorem f3cIsLineValue_f3cI7_dot_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsLineValue i7SixLine true f3cI7 f3cDotI7 ε := by
  obtain ⟨v, hv, he⟩ :=
    f3cVal_exists_lineValue_of_irr f3cJet7 f3cTab7 rfl (G := i7SixLine.G) rfl f3cDotI7
    f3cDotI7 (by decide +kernel) (by decide +kernel) ![2, 1, 1, 1, 1, 1] (by decide +kernel)
    (by decide +kernel) i7LPWeight 2 (by norm_num) i7SixLine.eventually_integrableOn_line hd
  refine f3cIsLineValue_dotI7 (v := v) ?_ ?_
  · rw [show i7FacePoly = fun x => i7SixLine.G.eval x from funext fun x => (i7LPPoly_eval x).symm]
    exact hv
  · exact he.trans (by
      simp only [Fin.sum_univ_six, Fin.prod_univ_six]
      norm_num [Gamma_one]
      exact Or.inl (div_eq_mul_inv _ _).symm)

theorem f3cIsLineValue_f3cI7_dot {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsLineValue i7SixLine true f3cI7 f3cDotI7 ε :=
  f3cIsLineValue_f3cI7_dot_of_irr (irr_four_sub_two_mul him)

/-! ### `I₁₀` -/

private def unitEmb10 : Fin 5 ↪ Fin 6 := ⟨![3, 0, 5, 1, 4], by decide⟩

private theorem unitPoly10 (x : Fin 5 → ℝ) :
    i7SixLine.G.eval (mellinZeroExtend unitEmb10 x) = f3cI10Active x := by
  have h := jetFacePoly_eval unitEmb10 (ZPoly.ofN i7SixLine.G) x
  rw [ZPoly.eval_ofN,
    show jetFacePoly 6 (List.ofFn fun i => (unitEmb10 i : ℕ)) (ZPoly.ofN i7SixLine.G) =
    [([1, 0, 1, 0, 1], 1), ([1, 0, 1, 1, 0], 1), ([1, 0, 0, 1, 1], 1), ([1, 0, 1, 2, 0], 1),
     ([1, 0, 0, 2, 1], 1), ([0, 1, 1, 0, 1], 1), ([1, 1, 1, 0, 0], 1), ([0, 1, 1, 1, 0], 1),
     ([0, 1, 0, 1, 1], 1), ([1, 1, 0, 1, 0], 1), ([1, 1, 1, 1, 0], 2), ([0, 1, 1, 2, 0], 1),
     ([0, 1, 0, 2, 1], 1), ([1, 1, 0, 2, 0], 1), ([0, 2, 1, 0, 1], 1), ([1, 2, 1, 0, 0], 1),
     ([0, 2, 1, 1, 0], 1), ([0, 2, 0, 1, 1], 1), ([1, 2, 0, 1, 0], 1)] from by decide +kernel] at h
  rw [h]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [f3cI10Active]
  ring

/-- **The unit value of `I₁₀`** for `f3cI7`. -/
theorem f3cIsUnitValue_I7_I10_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue f3cI10Active f3cI7 f3cLRI10 ε :=
  f3cIsUnitValue_of_face_of_irr f3cJet7 f3cTab7 rfl (G := i7SixLine.G) rfl f3cLRI10
    [1, 1, 1, 0, 1, 0, 1, 0, 0] (by decide +kernel) (by decide +kernel)
    [1, 1, 0, 1, 1, 1] (by decide +kernel) unitEmb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0, [0, 0, 0, 1, 1, 1]), (3, [-2, -1, 0, -2, -2, -1]), (4, [0, 0, 0, 0, 0, -1]),
     (8, [1, 1, 0, 1, 1, 1]), (11, [0, 0, 0, -1, 0, 0]), (12, [1, 0, 0, 1, 0, 0])]
    (by decide +kernel) (by decide +kernel) unitPoly10 hd

theorem f3cIsUnitValue_I7_I10 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsUnitValue f3cI10Active f3cI7 f3cLRI10 ε :=
  f3cIsUnitValue_I7_I10_of_irr (irr_four_sub_two_mul him)

/-! ### `I₁₆` -/

private def unitEmb16 : Fin 4 ↪ Fin 6 := ⟨![1, 0, 3, 4], by decide⟩

private theorem unitPoly16 (x : Fin 4 → ℝ) :
    i7SixLine.G.eval (mellinZeroExtend unitEmb16 x) = d8I16Poly x := by
  have h := jetFacePoly_eval unitEmb16 (ZPoly.ofN i7SixLine.G) x
  rw [ZPoly.eval_ofN,
    show jetFacePoly 6 (List.ofFn fun i => (unitEmb16 i : ℕ)) (ZPoly.ofN i7SixLine.G) =
    [([1, 0, 1, 1], 1), ([2, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([2, 1, 0, 1], 1),
     ([2, 1, 1, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1)] from by decide +kernel] at h
  rw [h]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [d8I16Poly]
  ring

/-- **The unit value of `I₁₆`** for `f3cI7`. -/
theorem f3cIsUnitValue_I7_I16_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue d8I16Poly f3cI7 f3cLRI16 ε :=
  f3cIsUnitValue_of_face_of_irr f3cJet7 f3cTab7 rfl (G := i7SixLine.G) rfl f3cLRI16
    [1, 1, 0, 0, 1, 0, 1, 0, 0] (by decide +kernel) (by decide +kernel)
    [1, 1, 0, 1, 1, 0] (by decide +kernel) unitEmb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(4, [0, -1, 0, 1, 1, 0]), (9, [0, 1, 0, 0, 0, 0]), (18, [-1, 0, 0, -2, -1, 0]),
     (19, [0, 0, 0, 0, -1, 0]), (34, [1, 0, 0, 1, 1, 0])]
    (by decide +kernel) (by decide +kernel) unitPoly16 hd

theorem f3cIsUnitValue_I7_I16 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsUnitValue d8I16Poly f3cI7 f3cLRI16 ε :=
  f3cIsUnitValue_I7_I16_of_irr (irr_four_sub_two_mul him)

/-! ### `I₁₄` -/

private def unitEmb14 : Fin 4 ↪ Fin 6 := ⟨![0, 1, 3, 5], by decide⟩

private theorem unitPoly14 (x : Fin 4 → ℝ) :
    i7SixLine.G.eval (mellinZeroExtend unitEmb14 x) = i14ActivePoly x := by
  have h := jetFacePoly_eval unitEmb14 (ZPoly.ofN i7SixLine.G) x
  rw [ZPoly.eval_ofN,
    show jetFacePoly 6 (List.ofFn fun i => (unitEmb14 i : ℕ)) (ZPoly.ofN i7SixLine.G) =
    [([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1),
     ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1),
     ([2, 1, 1, 0], 1)] from by decide +kernel] at h
  rw [h]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly]
  ring

/-- **The unit value of `I₁₄`** for `f3cI7`. -/
theorem f3cIsUnitValue_I7_I14_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue i14ActivePoly f3cI7 f3cLRI14 ε :=
  f3cIsUnitValue_of_face_of_irr f3cJet7 f3cTab7 rfl (G := i7SixLine.G) rfl f3cLRI14
    [1, 0, 1, 0, 1, 0, 1, 0, 0] (by decide +kernel) (by decide +kernel)
    [1, 1, 0, 1, 0, 1] (by decide +kernel) unitEmb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(3, [-2, -1, 0, -1, 0, -1]), (8, [1, 1, 0, 1, 0, 1]), (12, [1, 0, 0, 1, 0, 1]),
     (17, [0, 0, 0, -1, 0, 0]), (19, [0, 0, 0, 0, 0, -1])]
    (by decide +kernel) (by decide +kernel) unitPoly14 hd

theorem f3cIsUnitValue_I7_I14 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsUnitValue i14ActivePoly f3cI7 f3cLRI14 ε :=
  f3cIsUnitValue_I7_I14_of_irr (irr_four_sub_two_mul him)

/-! ### `I₁₂` -/

private def unitEmb12 : Fin 4 ↪ Fin 6 := ⟨![0, 1, 3, 2], by decide⟩

private theorem unitPoly12 (x : Fin 4 → ℝ) :
    i7SixLine.G.eval (mellinZeroExtend unitEmb12 x) = (bananaPoly false).eval x := by
  have h := ZPoly.eval_eq_of_isZeroB (P := jetFacePoly 6 (List.ofFn fun i => (unitEmb12 i : ℕ))
    (ZPoly.ofN i7SixLine.G)) (Q := ZPoly.ofN (bananaPoly false)) (by decide +kernel) x
  rwa [← jetFacePoly_eval, ZPoly.eval_ofN, ZPoly.eval_ofN] at h

/-- **The unit value of `I₁₂`** for `f3cI7`. -/
theorem f3cIsUnitValue_I7_I12_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue (fun x : Fin 4 → ℝ => (bananaPoly false).eval x) f3cI7 f3cLRI12 ε :=
  f3cIsUnitValue_of_face_of_irr f3cJet7 f3cTab7 rfl (G := i7SixLine.G) rfl f3cLRI12
    [1, 0, 0, 0, 1, 0, 1, 1, 0] (by decide +kernel) (by decide +kernel)
    [1, 1, 1, 1, 0, 0] (by decide +kernel) unitEmb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(5, [-2, -1, -1, -1, 0, 0]), (7, [0, 0, 1, 0, 0, 0]), (10, [1, 1, 0, 1, 0, 0]),
     (14, [1, 0, 0, 1, 0, 0]), (21, [0, 0, 0, -1, 0, 0])]
    (by decide +kernel) (by decide +kernel) unitPoly12 hd

theorem f3cIsUnitValue_I7_I12 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsUnitValue (fun x : Fin 4 → ℝ => (bananaPoly false).eval x) f3cI7 f3cLRI12 ε :=
  f3cIsUnitValue_I7_I12_of_irr (irr_four_sub_two_mul him)

/-! ### `I₁₈` -/

private def unitEmb18 : Fin 3 ↪ Fin 6 := ⟨![0, 1, 2], by decide⟩

private theorem unitPoly18 (x : Fin 3 → ℝ) :
    i7SixLine.G.eval (mellinZeroExtend unitEmb18 x) = tadpoleCubePoly x := by
  have h := jetFacePoly_eval unitEmb18 (ZPoly.ofN i7SixLine.G) x
  rw [ZPoly.eval_ofN,
    show jetFacePoly 6 (List.ofFn fun i => (unitEmb18 i : ℕ)) (ZPoly.ofN i7SixLine.G) =
    [([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)] from by decide +kernel] at h
  rw [h]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly]
  ring

/-- **The unit value of `I₁₈`** for `f3cI7`. -/
theorem f3cIsUnitValue_I7_I18_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue tadpoleCubePoly f3cI7 f3cLRI18 ε :=
  f3cIsUnitValue_of_face_of_irr f3cJet7 f3cTab7 rfl (G := i7SixLine.G) rfl f3cLRI18
    [0, 0, 0, 0, 1, 0, 1, 1, 0] (by decide +kernel) (by decide +kernel)
    [1, 1, 1, 0, 0, 0] (by decide +kernel) unitEmb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(21, [-1, -1, -1, 0, 0, 0]), (24, [0, 0, 1, 0, 0, 0]), (28, [0, 1, 0, 0, 0, 0]),
     (36, [1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) unitPoly18 hd

theorem f3cIsUnitValue_I7_I18 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsUnitValue tadpoleCubePoly f3cI7 f3cLRI18 ε :=
  f3cIsUnitValue_I7_I18_of_irr (irr_four_sub_two_mul him)

end QED.ThreeLoopE
