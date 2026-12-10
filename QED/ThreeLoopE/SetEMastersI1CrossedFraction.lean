/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RatioAffine

/-!
# Affine factors in the crossed-pair fraction

At fixed scale the electron pairs (0, 3) and (1, 4) have fractions
`x` and `y`. Most factors are products of affine terms in their
relative size `u`. The factor at index fifteen splits after a
rational change of scale. The table excludes the scale collision
at index nine.
-/

public section

namespace QED.ThreeLoopE

/-- Rationalize the crossed-fraction quadratic (1+s A(1-A)). -/
theorem i1CrossedFraction_scaleQuadratic {s r b d : ℝ} (hr : 1-r^2 ≠ 0)
    (hs : s*(1-r^2)=4*r^2) :
    1+s*(b+d)*(1-(b+d)) =
      (1-r*(2*b+2*d-1))*(1+r*(2*b+2*d-1))/(1-r^2) := by
  apply (eq_div_iff hr).2
  calc
    _ = 1-r^2+(s*(1-r^2))*(b+d)*(1-(b+d)) := by ring
    _ = _ := by rw [hs]; ring

/-- Factor rows in the first crossed-pair fraction. -/
@[expose] noncomputable def i1CrossedFractionRow (s r x y : ℝ) : Fin 19 → ℝ × List (ℝ × ℝ) :=
  let u : ℝ × ℝ := (0,1)
  let v : ℝ × ℝ := (1,-1)
  let c := s*(1-x)
  let b := s*y
  let e := s*y*(1-y)
  let h := s*(x*(1-x)-y*(1-y))
  ![(s,[]),
    (1,[(1+b,-b)]),
    (1,[(1,c)]),
    (1,[(1+b,s*(x-y))]),
    (1,[(1+b,s*(1-x-y))]),
    (1,[(1+s*(1-y),s*(y-x))]),
    (1,[u,(x+c*y,c*(x-y))]),
    (1,[v,(1-y+b*(1-y),b*(y-x))]),
    (1,[u,(1+c*y,c*(x-y))]),
    (0,[]),
    (1,[v,(1+b*(1-y),b*(y-x))]),
    (1,[u,(1+b,s*(x*(1-x)-y))]),
    (1,[v,(1+e,s*(1-x)-e)]),
    (1+c,[u]),
    (1+b,[v]),
    (1/(1-r^2),[(1-r*(2*y-1),-2*r*(x-y)),(1+r*(2*y-1),2*r*(x-y))]),
    (1,[u,v,(x+e,h)]),
    (1,[u,v,(1-y+e,h)]),
    (1,[u,v,(1+e,h)])]

private theorem i1CrossedFractionRow_fifteen {s r x y u : ℝ} (hr : 1-r^2 ≠ 0)
    (hs : s*(1-r^2)=4*r^2) :
    let a := u*x
    let b := (1-u)*y
    let c := u*(1-x)
    let d := (1-u)*(1-y)
    (i1RatioScaleFactor a b c d 15).1+(i1RatioScaleFactor a b c d 15).2*s =
      i1ScaleAffineProduct (i1CrossedFractionRow s r x y 15) u := by
  let A := u*x+(1-u)*y
  change _ = _
  have E : u*(1-x)+(1-u)*(1-y) = 1-A := by unfold A; ring
  have H := i1CrossedFraction_scaleQuadratic (b := u*x) (d := (1-u)*y) hr hs
  calc
    _ = 1+s*A*(1-A) := by norm_num [i1RatioScaleFactor]; rw [E]; unfold A; ring
    _ = _ := by
      change 1+s*A*(1-A) = _ at H
      rw [H]
      norm_num [i1ScaleAffineProduct, i1CrossedFractionRow]
      ring

/-- The factor table is exact after rationalizing the scale. -/
theorem i1CrossedFractionRow_eq {s r x y u : ℝ} (hr : 1-r^2 ≠ 0)
    (hs : s*(1-r^2)=4*r^2) {i : Fin 19} (hi : i ≠ 9) :
    let a := u*x
    let b := (1-u)*y
    let c := u*(1-x)
    let d := (1-u)*(1-y)
    (i1RatioScaleFactor a b c d i).1+(i1RatioScaleFactor a b c d i).2*s =
      i1ScaleAffineProduct (i1CrossedFractionRow s r x y i) u := by
  fin_cases i
  all_goals first
    | exact (hi rfl).elim
    | exact i1CrossedFractionRow_fifteen hr hs
    | norm_num [i1CrossedFractionRow, i1RatioScaleFactor, i1ScaleAffineProduct]
      try ring

end QED.ThreeLoopE
