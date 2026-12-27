/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartOneRest
public import QED.FourLoop.SetOneD.Num.TwoRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The relation for the loops with one photon and one mass insertion

`one_relation`, `oneEquation`: the relation `OneEquation` between the loops with one photon and one
mass insertion and the masters, from the row `row_one` of the reduction. The two sides differ by a
multiple of `s` times the cube of the tadpole, which does not depend on `s`.
-/

public section

open Filter Topology QED.DimReg.GaussCert QED.FourLoop.QuenchedLoop.Num.Red
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.ThreeLoopE.ThmR QED.FourLoop.QuenchedLoop.Electron
open QED.FourLoop.QuenchedLoop.Num.TwoLoop

namespace QED.FourLoop.QuenchedLoop.Num

/-- The cube of the tadpole does not depend on `s`. -/
private theorem up4_still {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    at' up4 d s = (⟨up4, true⟩ : Point).val d 0 := by
  have h1 := up_val rfl (prod4 false) hd hs
  have h2 := up_val rfl (prod4 true) hd hs
  have h3 : (⟨low4, true⟩ : Point).val d s = (⟨low4, false⟩ : Point).val d s := still_val 1 d s
  obtain ⟨-, d2, -, d4, -⟩ := dims_ne hd
  have h4 : (d - 2) * (d - 4) / 4 ≠ 0 := by positivity
  exact mul_left_cancel₀ h4 (h1.symm.trans (h3.symm.trans h2))

private theorem point0 : masterPoint 0 = ⟨up4, false⟩ := by
  rw [masterPoint]; congr 1

private theorem point6 : masterPoint 6 = ⟨up5, false⟩ := by
  rw [masterPoint]; congr 1

private theorem point7 : masterPoint 7 = ⟨up6, false⟩ := by
  rw [masterPoint]; congr 1

private theorem point8 : masterPoint 8 = ⟨up7, false⟩ := by
  rw [masterPoint]; congr 1

private theorem point20 : masterPoint 20 = ⟨up8, false⟩ := by
  rw [masterPoint]; congr 1

/-- The coefficient of number `i` in the relation. -/
private def oneCoeff (i : ℕ) : List (List ℤ) := (oneRow.getD i (0, 0, [])).2.2

private theorem oneRow_eq : oneRow = [(0, 1, oneCoeff 0), (6, 1, oneCoeff 1), (7, 1, oneCoeff 2),
    (8, 1, oneCoeff 3), (20, 1, oneCoeff 4)] := rfl

/-- The two denominators. -/
private theorem den_eq (d s : ℝ) : 576 * d * s * (d - 5) * pv oneDen s (epsAt d) =
    (d - 4) * (s + 2) * evL rowQ1 d s := by
  simp only [oneDen, rowQ1, evL_cons, evL_nil, pv_cons, pv_nil, ev_cons, ev_nil, epsAt]
  push_cast
  ring

private theorem coeff0 (d s : ℝ) : 3 * d * (d - 5) * (d - 2) * pv (oneCoeff 0) s (epsAt d) =
    (s + 2) * evL rowP1_4 d s - s * pv oneDen s (epsAt d) *
      ((d - 4) ^ 2 * (d - 2) ^ 3 * (d - 1) * (5 * d ^ 2 - 33 * d + 34)) := by
  simp only [oneCoeff, oneRow, List.getD_cons_zero, oneDen, rowP1_4, evL_cons,
    evL_nil, pv_cons, pv_nil, ev_cons, ev_nil, epsAt]
  push_cast
  ring

private theorem coeff1 (d s : ℝ) : 3 * d * (d - 5) * (d - 2) * pv (oneCoeff 1) s (epsAt d) =
    (s + 2) * evL rowP1_5 d s := by
  simp only [oneCoeff, oneRow, List.getD_cons_zero, List.getD_cons_succ, rowP1_5, evL_cons,
    evL_nil, pv_cons, pv_nil, ev_cons, ev_nil, epsAt]
  push_cast
  ring

private theorem coeff2 (d s : ℝ) : 3 * d * (d - 5) * (d - 2) * pv (oneCoeff 2) s (epsAt d) =
    (s + 2) * evL rowP1_6 d s := by
  simp only [oneCoeff, oneRow, List.getD_cons_zero, List.getD_cons_succ, rowP1_6, evL_cons,
    evL_nil, pv_cons, pv_nil, ev_cons, ev_nil, epsAt]
  push_cast
  ring

private theorem coeff3 (d s : ℝ) : 3 * d * (d - 5) * (d - 2) * pv (oneCoeff 3) s (epsAt d) =
    (s + 2) * evL rowP1_7 d s := by
  simp only [oneCoeff, oneRow, List.getD_cons_zero, List.getD_cons_succ, rowP1_7, evL_cons,
    evL_nil, pv_cons, pv_nil, ev_cons, ev_nil, epsAt]
  push_cast
  ring

private theorem coeff4 (d s : ℝ) : 3 * d * (d - 5) * (d - 2) * pv (oneCoeff 4) s (epsAt d) =
    (s + 2) * evL rowP1_8 d s := by
  simp only [oneCoeff, oneRow, List.getD_cons_zero, List.getD_cons_succ, rowP1_8, evL_cons,
    evL_nil, pv_cons, pv_nil, ev_cons, ev_nil, epsAt]
  push_cast
  ring

/-- The coefficient of `s` in the relation: a multiple of the cube of the tadpole. -/
noncomputable def oneSlope (d : ℝ) : ℝ :=
  -((d - 4) ^ 3 * (d - 2) ^ 3 * (d - 1) * (5 * d ^ 2 - 33 * d + 34)) / (576 * d * (d - 5)) *
    (⟨up4, true⟩ : Point).val d 0

/-- **The relation for the loops with one photon and one mass insertion**, for all `s > 0`, with the
multiple of `s`. -/
theorem one_relation {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    s ^ 1 * pv oneDen s (epsAt d) * (48 * tadUnit d * (s * photonOne oneTableD (only · 0) d s +
      0 + oneSlope d * s)) = masterSum oneRow d s := by
  rw [oneSlope]
  obtain ⟨d0, d2, d3, d4, d5⟩ := dims_ne hd
  have s0 := hs.ne'
  have h := row_one hd hs
  rw [rowE1, combOf_cons up4 rfl rfl, combOf_cons up5 rfl rfl, combOf_cons up6 rfl rfl,
    combOf_cons up7 rfl rfl, combOf_cons up8 rfl rfl, combOf_nil] at h
  have h4 : (⟨up4, false⟩ : Point).val d s = _ := up4_still hd hs
  have ht : tadUnit d * ((d - 4) * (d - 2)) = 4 := by
    have e : epsAt d * (epsAt d - 1) = (d - 4) * (d - 2) / 4 := by unfold epsAt; ring
    rw [tadUnit, e, one_div_div]
    exact div_mul_cancel₀ _ (mul_ne_zero d4 d2)
  have hb := div_mul_cancel₀ (-((d - 4) ^ 3 * (d - 2) ^ 3 * (d - 1) * (5 * d ^ 2 - 33 * d + 34)))
    (show 576 * d * (d - 5) ≠ 0 by positivity)
  simp only [masterSum, oneRow_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, point0,
    point6, point7, point8, point20]
  rw [← h4]
  have c0 := coeff0 d s
  have c1 := coeff1 d s
  have c2 := coeff2 d s
  have c3 := coeff3 d s
  have c4 := coeff4 d s
  have cQ := den_eq d s
  generalize photonOne oneTableD (only · 0) d s = P at *
  generalize (⟨up4, false⟩ : Point).val d s = y4 at *
  generalize (⟨up5, false⟩ : Point).val d s = y5 at *
  generalize (⟨up6, false⟩ : Point).val d s = y6 at *
  generalize (⟨up7, false⟩ : Point).val d s = y7 at *
  generalize (⟨up8, false⟩ : Point).val d s = y8 at *
  generalize tadUnit d = t at *
  generalize -((d - 4) ^ 3 * (d - 2) ^ 3 * (d - 1) * (5 * d ^ 2 - 33 * d + 34)) /
    (576 * d * (d - 5)) = b at *
  have hK : 3 * d * (d - 5) * (d - 2) * (d - 4) ≠ 0 := by positivity
  refine mul_left_cancel₀ hK ?_
  generalize pv oneDen s (epsAt d) = Q at *
  generalize pv (oneCoeff 0) s (epsAt d) = r0 at *
  generalize pv (oneCoeff 1) s (epsAt d) = r1 at *
  generalize pv (oneCoeff 2) s (epsAt d) = r2 at *
  generalize pv (oneCoeff 3) s (epsAt d) = r3 at *
  generalize pv (oneCoeff 4) s (epsAt d) = r4 at *
  linear_combination 144 * d * (d - 5) * s * Q * (s * P + b * y4 * s) * ht + s ^ 2 * Q * y4 * hb +
    s * P * cQ + (d - 4) * s * (s + 2) * h - (d - 4) * s * (y4 * c0 + y5 * c1 + y6 * c2 + y7 * c3 +
      y8 * c4)

/-- **The relation `OneEquation`.** -/
theorem oneEquation : OneEquation oneTableD := by
  filter_upwards [toFour_dims] with d hd
  refine ⟨0, oneSlope d, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact one_relation hd hs

end QED.FourLoop.QuenchedLoop.Num

end
