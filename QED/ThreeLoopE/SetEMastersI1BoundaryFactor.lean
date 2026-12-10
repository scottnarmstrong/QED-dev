/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1BoundaryLogs
public import QED.ThreeLoopE.SetEMastersI1RatioAffine

/-!
# Monomial extraction from the scale-factor table

The factor at index zero is the radial coordinate. The others have
explicit leading terms at zero. This supplies the logarithmic
models for the lower endpoint of every adjacent-ratio fiber.
-/

public section

open Set Real Filter Topology

namespace QED.ThreeLoopE

/-- The affine scale factor with its monomial removed at index zero. -/
@[expose] def i1RatioUnitFactor (t a b c d : ℝ) (i : Fin 19) : ℝ :=
  if i = 0 then 1 else
    (i1RatioScaleFactor a b c d i).1+(i1RatioScaleFactor a b c d i).2*t

/-- The factor left after extracting the scale monomial from an affine row. -/
@[expose] def i1RatioUnitRow (t a b c d : ℝ) (row : ℝ × List (Fin 19)) : ℝ :=
  row.1 * (row.2.map (i1RatioUnitFactor t a b c d)).prod

/-- The affine product is its leading unit times a known power of the scale. -/
theorem i1RatioScaleRow_monomial (t a b c d : ℝ) (row : ℝ × List (Fin 19)) :
    i1RatioScaleRowValue t a b c d row = t^(row.2.count 0)*i1RatioUnitRow t a b c d row := by
  obtain ⟨k,l⟩ := row
  have E (i : Fin 19) : (i1RatioScaleFactor a b c d i).1 +
      (i1RatioScaleFactor a b c d i).2*t =
        t^(if i=0 then (1:ℕ) else 0)*i1RatioUnitFactor t a b c d i := by
    by_cases h : i=0
    · subst i
      simp [i1RatioScaleFactor,i1RatioUnitFactor]
    · simp [i1RatioUnitFactor,h]
  have F : (l.map (fun i => (i1RatioScaleFactor a b c d i).1+
      (i1RatioScaleFactor a b c d i).2*t)).prod =
      t^(l.count 0)*(l.map (i1RatioUnitFactor t a b c d)).prod := by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,E,ih,
        List.count_cons]
      by_cases h : hd=0
      · simp [h, pow_add]
        ring
      · simp [h]
        ring
  change (l.map ((fun p : ℝ × ℝ => p.1+p.2*t) ∘ i1RatioScaleFactor a b c d)).prod = _ at F
  simp only [i1RatioScaleRowValue, i1ScaleAffineProduct, i1RatioUnitRow, List.map_map, F]
  ring

private theorem i1RatioUnitFactor_differentiable {a b c d : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (hc : DifferentiableAt ℝ c 0) (hd : DifferentiableAt ℝ d 0) (i : Fin 19) :
    DifferentiableAt ℝ (fun t => i1RatioUnitFactor t (a t) (b t) (c t) (d t) i) 0 := by
  unfold i1RatioUnitFactor
  fin_cases i <;> norm_num [i1RatioScaleFactor] <;> fun_prop

/-- The leading factor of each row is differentiable along a smooth amplitude path. -/
theorem differentiableAt_i1RatioUnitRow {a b c d k : ℝ → ℝ} (l : List (Fin 19))
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (hc : DifferentiableAt ℝ c 0) (hd : DifferentiableAt ℝ d 0) (hk : DifferentiableAt ℝ k 0) :
    DifferentiableAt ℝ (fun t => i1RatioUnitRow t (a t) (b t) (c t) (d t) (k t,l)) 0 := by
  have H : DifferentiableAt ℝ (fun t =>
      (l.map (i1RatioUnitFactor t (a t) (b t) (c t) (d t))).prod) 0 := by
    induction l with
    | nil => exact differentiableAt_const (1 : ℝ)
    | cons i l ih =>
      simpa only [List.map_cons,List.prod_cons] using
        (i1RatioUnitFactor_differentiable ha hb hc hd i).fun_mul ih
  exact hk.mul H

/-- Multiplication and division of extracted monomials at a positive scale. -/
theorem i1BoundaryMonomial_div {m n : ℤ} {s a b : ℝ} (hs : 0 < s) :
    (s^m*a)/(s^n*b) = s^(m-n)*(a/b) := by
  rw [mul_div_mul_comm, zpow_sub₀ hs.ne']

/-- The intercept at index six has exactly the displayed quadratic small-scale factor. -/
theorem i1RatioScaleInterceptSix_monomial (s a b c d : ℝ) :
    let X := a+c
    let Y := b+d
    (i1LastAffine (i1ScaleAmplitudePoint s a b c d) 6).1 =
      s^2*(X*Y+(X+Y)*X*Y*s+(X+Y)*(Y*a*c+X*b*d)*s^2) := by
  norm_num [i1LastAffine,i1ScaleAmplitudePoint]
  ring

end QED.ThreeLoopE
