/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2TriPrim
public import QED.ThreeLoopD.SetDMastersI5C2TriSub
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Outer triangle integral for the second kernel coefficient

The inner triangle integral is evaluated by the two polylogarithm
primitives. The remaining triangle variable is `v` in `(0, 1)`.
-/

public section

open MeasureTheory Set Real

namespace QED.ThreeLoopD

/-- The remaining integrand after integrating the three inner triangle log moments. -/
@[expose] noncomputable def i5C2KernelV (ξ v : ℝ) : ℝ :=
  let y := 1 - ξ
  let t := y ^ 2 / ξ
  let x := v * y
  let r := x ^ 2 / t
  let μ := i5U ξ v
  let a := 1 / r
  let C := log t - 4 * log (1 + r) + 3 * log r
  let q := i5C2TriCut ξ v
  let P1 := i5C2TriMom1Prim a C 1 - i5C2TriMom1Prim a C q
  let P2 := i5C2TriMom2Prim a C 1 - i5C2TriMom2Prim a C q
  let k := y / √t
  let k' := x / √t
  y / (2 * μ * x) * ((y - x) * P2 +
    2 * (y * (i5C2AngularJ k k' + i5C2AngularW k) -
      x * (i5C2AngularJ k' k' + i5C2AngularW k')) * P1 -
    (y * i5C2AngularCorrection k k' - x * i5C2AngularCorrection k' k') * log q)

/-- The lower endpoint lies strictly in the unit interval. -/
theorem i5C2_triCut_mem {ξ v : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    i5C2TriCut ξ v ∈ Ioo (0 : ℝ) 1 := by
  have hx0 := hξ.1
  have hv0 := hv.1
  set y := 1 - ξ
  have hy : 0 < y := sub_pos.mpr hξ.2
  set t := y ^ 2 / ξ
  have ht : 0 < t := by positivity
  set x := v * y
  have hx : 0 < x := by positivity
  set r := x ^ 2 / t
  have hr : 0 < r := by positivity
  set μ := i5U ξ v
  have hμ : 0 < μ := i5U_pos hξ hv
  have hm : μ = t / x - x - t := i5U_eq hξ hv.1
  have hnum : x - μ * r = x ^ 2 * (x + t) / t := by
    rw [hm]
    dsimp only [r]
    field_simp
    ring
  change (x - μ * r) / (x + μ) ∈ Ioo 0 1
  constructor
  · rw [hnum]
    positivity
  · rw [div_lt_one (by positivity)]
    nlinarith [mul_pos hμ hr]

private theorem i5C2_integral_triInv {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    (∫ u in Ioo q 1, 1 / u) = -log q := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq.2.le]
  have hq' : (0 : ℝ) ∉ uIcc q 1 := by
    rw [uIcc_of_le hq.2.le]
    exact fun h => hq.1.not_ge h.1
  simp only [one_div, integral_inv hq', log_inv]

/-- Evaluation of the inner triangle integral in the second kernel coefficient. -/
theorem i5C2_integral_kernelUV_eq_outer {ξ v : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    (∫ c in Ioo 0 (i5U ξ v), i5C2KernelUV ξ v c) = i5C2KernelV ξ v := by
  have hx0 := hξ.1
  have hv0 := hv.1
  set y := 1 - ξ
  have hy : 0 < y := sub_pos.mpr hξ.2
  set t := y ^ 2 / ξ
  have ht : 0 < t := by positivity
  set x := v * y
  have hx : 0 < x := by positivity
  set r := x ^ 2 / t
  have hr : 0 < r := by positivity
  set a := 1 / r
  have ha : 0 < a := by positivity
  set C := log t - 4 * log (1 + r) + 3 * log r
  set q := i5C2TriCut ξ v
  have hq : q ∈ Ioo 0 1 := i5C2_triCut_mem hξ hv
  set k := y / √t
  set k' := x / √t
  rw [i5C2_integral_kernelUV hξ hv]
  change y / (2 * i5U ξ v * x) * (∫ w in Ioo q 1,
    (i5C2AngularPoly t y x (i5C2TriLog t x w) -
      i5C2AngularPoly t x x (i5C2TriLog t x w)) / w) = _
  have hL (w : ℝ) : i5C2TriLog t x w = i5C2TriWeight a C w := by
    change C + log (1 - w) + 3 * log (1 + w / r) - 2 * log w =
      C + log (1 - w) + 3 * log (1 + a * w) - 2 * log w
    rw [show w / r = a * w by dsimp only [a]; ring]
  let B := 2 * (y * (i5C2AngularJ k k' + i5C2AngularW k) -
    x * (i5C2AngularJ k' k' + i5C2AngularW k'))
  let D := y * i5C2AngularCorrection k k' - x * i5C2AngularCorrection k' k'
  have e (w : ℝ) : (i5C2AngularPoly t y x (i5C2TriLog t x w) -
      i5C2AngularPoly t x x (i5C2TriLog t x w)) / w =
      (y - x) * (i5C2TriWeight a C w ^ 2 / w) + B * (i5C2TriWeight a C w / w) + D * (1 / w) := by
    rw [hL]
    unfold i5C2AngularPoly B D
    ring
  simp_rw [e]
  have i2 := (i5C2_integrableOn_triMom2 ha hq C).const_mul (y - x)
  have i1 := (i5C2_integrableOn_triMom1 ha hq C).const_mul B
  have i0 := (i5C2_integrableOn_triInv hq).const_mul D
  have hs := integral_add (i2.add i1) i0
  simp only [Pi.add_apply] at hs
  rw [hs, integral_add i2 i1, integral_const_mul, integral_const_mul, integral_const_mul,
    i5C2_integral_triMom2 ha hq C, i5C2_integral_triMom1 ha hq C, i5C2_integral_triInv hq]
  change _ = y / (2 * i5U ξ v * x) *
    ((y - x) * (i5C2TriMom2Prim a C 1 - i5C2TriMom2Prim a C q) +
      B * (i5C2TriMom1Prim a C 1 - i5C2TriMom1Prim a C q) - D * log q)
  ring

/-- The evaluated outer density is integrable on its whole interval. -/
theorem integrableOn_i5C2KernelV {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    IntegrableOn (i5C2KernelV ξ) (Ioo 0 1) :=
  (integrableOn_i5C2KernelUV_inner hξ).congr_fun
    (fun _ hv => i5C2_integral_kernelUV_eq_outer hξ hv) measurableSet_Ioo

/-- The second kernel coefficient after the two triangle logarithm integrations. -/
theorem i5C2_kernel_rep_outer {t : ℝ} (ht : 0 < t) :
    t * (i5KerC t 2).re =
      (2 * log 2 ^ 2 - 2 * log 2 + 2 - π ^ 2 / 6 -
          (1 - 2 * log 2) ^ 2) * i5F0 (i13Xi t) +
      (1 - 2 * log 2) * i5K1x (i13Xi t) +
      ∫ v in Ioo (0 : ℝ) 1, i5C2KernelV (i13Xi t) v := by
  rw [i5C2_kernel_rep ht]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  exact i5C2_integral_kernelUV_eq_outer ⟨i13Xi_pos ht.le, i13Xi_lt_one ht⟩ hv

end QED.ThreeLoopD
