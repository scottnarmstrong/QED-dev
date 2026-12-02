/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleStatic
public import QED.ThreeLoopD.SetDMastersI5C2HPL
import QED.ThreeLoopD.SetDMastersI5C1Prim
import QED.Polylog.HPLLowWeight

/-!
# Exact radial word sum of the closed kernel expression

The target for the outer integral subtracts the two lower
coefficients from the second kernel expression. Their rational
HPL terms compile to the same radial alphabet used for the outer
endpoint words.
-/

public section

open Set Real QED.Polylog
open QED.Polylog.HPL

namespace QED.ThreeLoopD

open I5C2ScaleTerm

/-- Rational HPL terms of `i5K1x`. -/
@[expose] def i5C2K1HplData : List I5C2Pole.AboveTerm :=
  [
(1, [.zetaTwo], [.one])
  , (1, [], [.zero, .one])
  , (-1, [], [.one, .zero])
  , (2, [], [.zero, .zero, .negOne])
  , (1, [], [.zero, .zero, .one])
  , (-1, [], [.zero, .negOne, .zero])
  , (-2, [], [.zero, .negOne, .one])
  , (1, [], [.zero, .one, .zero])
  , (-2, [], [.zero, .one, .negOne])
  , (2, [], [.zero, .one, .one])
  , (-1, [], [.one, .zero, .zero])
  , (6, [], [.one, .zero, .negOne]) ]

/-- Rational HPL terms of `i5K2x`. -/
@[expose] def i5C2K2HplData : List I5C2Pole.AboveTerm :=
  [
(1, [.zetaTwo], [.one])
  , (2, [.zetaThree], [.one])
  , (1, [.zetaTwo], [.zero, .negOne])
  , (-1, [.zetaTwo], [.zero, .one])
  , (2, [], [.zero, .one])
  , (1, [.zetaTwo], [.one, .zero])
  , (-2, [], [.one, .zero])
  , (-1, [], [.zero, .negOne, .zero])
  , (-2, [], [.zero, .negOne, .one])
  , (2, [], [.zero, .zero, .negOne])
  , (1, [], [.zero, .zero, .one])
  , (-2, [], [.zero, .one, .negOne])
  , (1, [], [.zero, .one, .zero])
  , (2, [], [.zero, .one, .one])
  , (6, [], [.one, .zero, .negOne])
  , (-1, [], [.one, .zero, .zero])
  , (2, [], [.zero, .negOne, .negOne, .zero])
  , (4, [], [.zero, .negOne, .negOne, .one])
  , (2, [], [.zero, .negOne, .zero, .negOne])
  , (-1, [], [.zero, .negOne, .zero, .zero])
  , (-2, [], [.zero, .negOne, .zero, .one])
  , (4, [], [.zero, .negOne, .one, .negOne])
  , (-2, [], [.zero, .negOne, .one, .zero])
  , (-4, [], [.zero, .negOne, .one, .one])
  , (-16, [], [.zero, .zero, .negOne, .negOne])
  , (3, [], [.zero, .zero, .negOne, .zero])
  , (8, [], [.zero, .zero, .zero, .negOne])
  , (-1, [], [.zero, .zero, .zero, .one])
  , (-1, [], [.zero, .zero, .one, .zero])
  , (2, [], [.zero, .zero, .one, .one])
  , (4, [], [.zero, .one, .negOne, .negOne])
  , (-2, [], [.zero, .one, .negOne, .zero])
  , (-4, [], [.zero, .one, .negOne, .one])
  , (-4, [], [.zero, .one, .zero, .negOne])
  , (1, [], [.zero, .one, .zero, .zero])
  , (4, [], [.zero, .one, .zero, .one])
  , (-4, [], [.zero, .one, .one, .negOne])
  , (4, [], [.zero, .one, .one, .one])
  , (-36, [], [.one, .zero, .negOne, .negOne])
  , (10, [], [.one, .zero, .negOne, .zero])
  , (8, [], [.one, .zero, .negOne, .one])
  , (22, [], [.one, .zero, .zero, .negOne])
  , (-1, [], [.one, .zero, .zero, .zero])
  , (-4, [], [.one, .zero, .zero, .one])
  , (8, [], [.one, .zero, .one, .negOne])
  , (-4, [], [.one, .zero, .one, .zero])
  , (4, [], [.one, .one, .zero, .one])
  , (-4, [], [.one, .one, .one, .zero]) ]

/-- Rational HPL terms of the leading kernel coefficient. -/
@[expose] def i5C2F0HplData : List I5C2Pole.AboveTerm :=
  [(1, [], [.zero, .one]), (-1, [], [.one, .zero])]

/-- Compile a rational HPL expression to radial words. -/
@[expose] def i5C2CompileHplData (L : List I5C2Pole.AboveTerm) : List I5C2ScaleTerm :=
  L.flatMap (fun p => mul (ofScalars [(p.1, p.2.1)]) (i5C2HplScale p.2.2))

private noncomputable def evalHplData (F : I5C2OuterScalar → ℂ) (s : ℝ)
    (L : List I5C2Pole.AboveTerm) : ℂ :=
  (L.map fun p => (p.1 : ℂ) * (p.2.1.map F).prod * I5C2Pole.i5HplSq p.2.2 s).sum

private theorem eval_compileHplData {s : ℝ} (hs : s ∈ Ioo 0 1) (F : I5C2OuterScalar → ℂ)
    (L : List I5C2Pole.AboveTerm) :
    eval F s (i5C2CompileHplData L) = evalHplData F s L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [i5C2CompileHplData] at ih ⊢
    rw [List.flatMap_cons, eval_append, ih, eval_mul hs, eval_ofScalars, eval_i5C2HplScale hs]
    simp [evalHplData, i5C2EvalSum]

private theorem evalF0Data {s : ℝ} (hs : s ∈ Ioo 0 1) (ρ : ℂ) :
    evalHplData (i5C2ScalePeriods ρ) s i5C2F0HplData = (i5F0 (s ^ 2) : ℂ) := by
  have hsq : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  simp [evalHplData, i5C2F0HplData, I5C2Pole.i5HplSq, i5F0, hpl_zero_one hsq,
    hpl_one_zero hsq, Li_two]
  ring

private theorem evalK1Data (s : ℝ) (ρ : ℂ) :
    evalHplData (i5C2ScalePeriods ρ) s i5C2K1HplData = (i5K1x (s ^ 2) : ℂ) := by
  unfold i5K1x
  norm_num [evalHplData, i5C2K1HplData, i5C2ScalePeriods, I5C2OuterScalar.value,
    I5C2Pole.i5HplSq]
  ring

private theorem evalK2Data (s : ℝ) (ρ : ℂ) :
    evalHplData (i5C2ScalePeriods ρ) s i5C2K2HplData = (i5K2x (s ^ 2) : ℂ) := by
  unfold i5K2x
  norm_num [evalHplData, i5C2K2HplData, i5C2ScalePeriods, I5C2OuterScalar.value,
    I5C2Pole.i5HplSq]
  ring

/-- The expected radial word sum for the outer integral. -/
@[expose] def i5C2ExpectedScale : List I5C2ScaleTerm :=
  i5C2CompileHplData i5C2K2HplData ++
    scale (-1) (mul
      (ofScalars [(1, []), (2, [.logTwo]), (-2, [.logTwo, .logTwo]), (-1, [.zetaTwo])])
      (i5C2CompileHplData i5C2F0HplData)) ++
    scale (-1) (mul (ofScalars [(1, []), (-2, [.logTwo])]) (i5C2CompileHplData i5C2K1HplData))

theorem eval_i5C2ExpectedScale {s : ℝ} (hs : s ∈ Ioo 0 1) (ρ : ℂ) :
    eval (i5C2ScalePeriods ρ) s i5C2ExpectedScale =
      ((i5K2x (s ^ 2) -
        (1 + 2 * log 2 - 2 * log 2 ^ 2 - π ^ 2 / 6) * i5F0 (s ^ 2) -
        (1 - 2 * log 2) * i5K1x (s ^ 2) : ℝ) : ℂ) := by
  simp only [i5C2ExpectedScale, eval_append, eval_scale, eval_mul hs, eval_ofScalars,
    eval_compileHplData hs, evalF0Data hs, evalK1Data, evalK2Data]
  norm_num [i5C2EvalSum, i5C2ScalePeriods, I5C2OuterScalar.value]
  ring

end QED.ThreeLoopD
