/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cValUnit
public import QED.ThreeLoopE.SetEF3cI17

/-!
# The values of `f3cI6` at the labels of the relation of `I₆`

The undotted and dotted `I₆` are line values of the six-line data (`f3cIsLineValue_f3cI6`,
`f3cIsLineValue_f3cI6_dot`). At the labels of `I₁₇`, `I₁₄`, `I₁₂`, `I₁₈` the value is the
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

/-- The value of `I₆` for `f3cI6`. -/
theorem f3cIsLineValue_f3cI6_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsLineValue i6SixLine false f3cI6 f3cLRI6 ε := by
  obtain ⟨v, hv, he⟩ :=
    f3cVal_exists_lineValue_of_irr f3cJet6 f3cTab6 rfl (G := i6SixLine.G) rfl f3cLRI6
    f3cLRI6 (by decide +kernel) (by decide +kernel) (fun _ => 1) (by decide +kernel)
    (fun _ => le_rfl) i6LPWeight 2 (by norm_num) i6SixLine.eventually_integrableOn_line hd
  refine f3cIsLineValue_I6 (v := v) ?_ ?_
  · rw [show i6FacePoly = fun x => i6SixLine.G.eval x from funext fun x => (i6LPPoly_eval x).symm]
    exact hv
  · exact he.trans (by
      simp only [Fin.sum_univ_six, Fin.prod_univ_six]
      norm_num [Gamma_one]
      exact Or.inl (div_eq_mul_inv _ _).symm)

theorem f3cIsLineValue_f3cI6 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsLineValue i6SixLine false f3cI6 f3cLRI6 ε :=
  f3cIsLineValue_f3cI6_of_irr (irr_four_sub_two_mul him)

/-- The value of the dotted `I₆` for `f3cI6`. -/
theorem f3cIsLineValue_f3cI6_dot_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsLineValue i6SixLine true f3cI6 f3cDotI6 ε := by
  obtain ⟨v, hv, he⟩ :=
    f3cVal_exists_lineValue_of_irr f3cJet6 f3cTab6 rfl (G := i6SixLine.G) rfl f3cDotI6
    f3cDotI6 (by decide +kernel) (by decide +kernel) ![1, 2, 1, 1, 1, 1] (by decide +kernel)
    (by decide +kernel) i6LPWeight 2 (by norm_num) i6SixLine.eventually_integrableOn_line hd
  refine f3cIsLineValue_dotI6 (v := v) ?_ ?_
  · rw [show i6FacePoly = fun x => i6SixLine.G.eval x from funext fun x => (i6LPPoly_eval x).symm]
    exact hv
  · exact he.trans (by
      simp only [Fin.sum_univ_six, Fin.prod_univ_six]
      norm_num [Gamma_one]
      exact Or.inl (div_eq_mul_inv _ _).symm)

theorem f3cIsLineValue_f3cI6_dot {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsLineValue i6SixLine true f3cI6 f3cDotI6 ε :=
  f3cIsLineValue_f3cI6_dot_of_irr (irr_four_sub_two_mul him)

/-! ### `I₁₇` -/

private def unitEmb17 : Fin 4 ↪ Fin 6 := ⟨![1, 3, 4, 5], by decide⟩

private theorem unitPoly17 (x : Fin 4 → ℝ) :
    i6SixLine.G.eval (mellinZeroExtend unitEmb17 x) = f3cI17Active x := by
  have h := jetFacePoly_eval unitEmb17 (ZPoly.ofN i6SixLine.G) x
  rw [ZPoly.eval_ofN,
    show jetFacePoly 6 (List.ofFn fun i => (unitEmb17 i : ℕ)) (ZPoly.ofN i6SixLine.G) =
    [([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([2, 0, 1, 1], 1),
     ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)] from by decide +kernel] at h
  rw [h]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [f3cI17Active]
  ring

/-- **The unit value of `I₁₇`** for `f3cI6`. -/
theorem f3cIsUnitValue_I6_I17_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue f3cI17Active f3cI6 f3cLRI17 ε :=
  f3cIsUnitValue_of_face_of_irr f3cJet6 f3cTab6 rfl (G := i6SixLine.G) rfl f3cLRI17
    [1, 1, 1, 0, 0, 1, 0, 0, 0] (by decide +kernel) (by decide +kernel)
    [0, 1, 0, 1, 1, 1] (by decide +kernel) unitEmb17
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0, [0, 0, 0, 1, 1, 1]), (3, [0, -1, 0, -2, -1, -1]), (4, [0, 0, 0, 0, -1, 0]),
     (5, [0, 0, 0, 0, 0, -1]), (11, [0, 1, 0, 1, 1, 1])]
    (by decide +kernel) (by decide +kernel) unitPoly17 hd

theorem f3cIsUnitValue_I6_I17 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsUnitValue f3cI17Active f3cI6 f3cLRI17 ε :=
  f3cIsUnitValue_I6_I17_of_irr (irr_four_sub_two_mul him)

/-! ### `I₁₄` -/

private def unitEmb14 : Fin 4 ↪ Fin 6 := ⟨![1, 2, 3, 4], by decide⟩

private theorem unitPoly14 (x : Fin 4 → ℝ) :
    i6SixLine.G.eval (mellinZeroExtend unitEmb14 x) = i14ActivePoly x := by
  have h := jetFacePoly_eval unitEmb14 (ZPoly.ofN i6SixLine.G) x
  rw [ZPoly.eval_ofN,
    show jetFacePoly 6 (List.ofFn fun i => (unitEmb14 i : ℕ)) (ZPoly.ofN i6SixLine.G) =
    [([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1),
     ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1),
     ([2, 1, 1, 0], 1)] from by decide +kernel] at h
  rw [h]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly]
  ring

/-- **The unit value of `I₁₄`** for `f3cI6`. -/
theorem f3cIsUnitValue_I6_I14_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue i14ActivePoly f3cI6 f3cLRI14 ε :=
  f3cIsUnitValue_of_face_of_irr f3cJet6 f3cTab6 rfl (G := i6SixLine.G) rfl f3cLRI14
    [1, 1, 0, 0, 0, 1, 0, 1, 0] (by decide +kernel) (by decide +kernel)
    [0, 1, 1, 1, 1, 0] (by decide +kernel) unitEmb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(1, [0, -2, -1, -1, -1, 0]), (2, [0, 1, 1, 1, 1, 0]), (5, [0, 1, 0, 1, 1, 0]),
     (6, [0, 0, 0, -1, 0, 0]), (7, [0, 0, 0, 0, -1, 0])]
    (by decide +kernel) (by decide +kernel) unitPoly14 hd

theorem f3cIsUnitValue_I6_I14 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsUnitValue i14ActivePoly f3cI6 f3cLRI14 ε :=
  f3cIsUnitValue_I6_I14_of_irr (irr_four_sub_two_mul him)

/-! ### `I₁₂` -/

private def unitEmb12 : Fin 4 ↪ Fin 6 := ⟨![0, 1, 4, 2], by decide⟩

private theorem unitPoly12 (x : Fin 4 → ℝ) :
    i6SixLine.G.eval (mellinZeroExtend unitEmb12 x) = (bananaPoly false).eval x := by
  have h := ZPoly.eval_eq_of_isZeroB (P := jetFacePoly 6 (List.ofFn fun i => (unitEmb12 i : ℕ))
    (ZPoly.ofN i6SixLine.G)) (Q := ZPoly.ofN (bananaPoly false)) (by decide +kernel) x
  rwa [← jetFacePoly_eval, ZPoly.eval_ofN, ZPoly.eval_ofN] at h

/-- **The unit value of `I₁₂`** for `f3cI6`. -/
theorem f3cIsUnitValue_I6_I12_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue (fun x : Fin 4 → ℝ => (bananaPoly false).eval x) f3cI6 f3cLRI12 ε :=
  f3cIsUnitValue_of_face_of_irr f3cJet6 f3cTab6 rfl (G := i6SixLine.G) rfl f3cLRI12
    [0, 1, 0, 1, 0, 1, 0, 1, 0] (by decide +kernel) (by decide +kernel)
    [1, 1, 1, 0, 1, 0] (by decide +kernel) unitEmb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(6, [-2, -1, -1, 0, -1, 0]), (9, [0, 0, 1, 0, 0, 0]), (14, [1, 1, 0, 0, 1, 0]),
     (17, [1, 0, 0, 0, 1, 0]), (22, [0, 0, 0, 0, -1, 0])]
    (by decide +kernel) (by decide +kernel) unitPoly12 hd

theorem f3cIsUnitValue_I6_I12 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsUnitValue (fun x : Fin 4 → ℝ => (bananaPoly false).eval x) f3cI6 f3cLRI12 ε :=
  f3cIsUnitValue_I6_I12_of_irr (irr_four_sub_two_mul him)

/-! ### `I₁₈` -/

private def unitEmb18 : Fin 3 ↪ Fin 6 := ⟨![0, 1, 2], by decide⟩

private theorem unitPoly18 (x : Fin 3 → ℝ) :
    i6SixLine.G.eval (mellinZeroExtend unitEmb18 x) = tadpoleCubePoly x := by
  have h := jetFacePoly_eval unitEmb18 (ZPoly.ofN i6SixLine.G) x
  rw [ZPoly.eval_ofN,
    show jetFacePoly 6 (List.ofFn fun i => (unitEmb18 i : ℕ)) (ZPoly.ofN i6SixLine.G) =
    [([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)] from by decide +kernel] at h
  rw [h]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly]
  ring

/-- **The unit value of `I₁₈`** for `f3cI6`. -/
theorem f3cIsUnitValue_I6_I18_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue tadpoleCubePoly f3cI6 f3cLRI18 ε :=
  f3cIsUnitValue_of_face_of_irr f3cJet6 f3cTab6 rfl (G := i6SixLine.G) rfl f3cLRI18
    [0, 0, 0, 1, 0, 1, 0, 1, 0] (by decide +kernel) (by decide +kernel)
    [1, 1, 1, 0, 0, 0] (by decide +kernel) unitEmb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(22, [-1, -1, -1, 0, 0, 0]), (24, [0, 0, 1, 0, 0, 0]), (27, [0, 1, 0, 0, 0, 0]),
     (32, [1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) unitPoly18 hd

theorem f3cIsUnitValue_I6_I18 {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsUnitValue tadpoleCubePoly f3cI6 f3cLRI18 ε :=
  f3cIsUnitValue_I6_I18_of_irr (irr_four_sub_two_mul him)

end QED.ThreeLoopE
