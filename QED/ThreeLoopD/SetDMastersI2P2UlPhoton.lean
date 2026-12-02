/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2Def
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import QED.ThreeLoopD.SetDMastersI2P2UlRect
import QED.ThreeLoopD.SetDMastersI2P1FRect
import QED.ThreeLoopD.SetDMastersI2P1UTot

/-!
# Mixed-moment integral in simplex and angular coordinates

The substitution in the photon lines expresses both 𝒰 and ℱ/𝒰 using
the parallel combination of the photon lines and the angular variable.
The same formula applies to the positive and negative parts of the
mixed logarithmic weight.
-/

public section

open Set MeasureTheory Real Function
open scoped ENNReal

namespace QED.ThreeLoopD

/-- The angular slice at fixed parallel photon-line variable `s`. -/
@[expose] noncomputable def i2P2Ul_slice (φ : ℝ → ℝ → ℝ) (A B C y s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / s) * ∫⁻ θ in Ioo (max 0 (1 - s / B)) (min 1 (s / A)),
    ENNReal.ofReal (φ ((s + C + y) * (s / (θ * (1 - θ)))) (1 + y ^ 2 / (s + C + y)) /
      (s + C + y) ^ 2)

/-- The photon-line change of variables, retaining both arguments of the weight. -/
theorem i2P2Ul_photon {φ : ℝ → ℝ → ℝ} (hφ : Measurable (uncurry φ))
    {x w y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (hy : 0 < y) :
    ∫⁻ y₇ in Ioi 0, ∫⁻ y₈ in Ioi 0, ENNReal.ofReal ((1 - w) *
        φ (i2U x w y y₇ y₈) (i2F x w y y₇ y₈ / i2U x w y y₇ y₈) /
          i2U x w y y₇ y₈ ^ 2) =
      ENNReal.ofReal (1 - w) * ∫⁻ s in Ioi 0,
        i2P2Ul_slice φ (w * (1 - w) * x) (w * (1 - w) * (1 - x))
          ((1 - w) ^ 2 * x * (1 - x)) y s := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hw0, hw1⟩ := hw
  have hx' : 0 < 1 - x := sub_pos.mpr hx1
  have hw' : 0 < 1 - w := sub_pos.mpr hw1
  let A := w * (1 - w) * x
  let B := w * (1 - w) * (1 - x)
  let C := (1 - w) ^ 2 * x * (1 - x)
  let G (s σ : ℝ) := ENNReal.ofReal (φ ((s + C + y) * σ) (1 + y ^ 2 / (s + C + y)) /
    (s + C + y) ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hG : Measurable (uncurry G) :=
    ENNReal.measurable_ofReal.comp ((hφ.comp (Measurable.prodMk (by fun_prop)
      (by fun_prop))).div (by fun_prop))
  change _ = ENNReal.ofReal (1 - w) * ∫⁻ s in Ioi 0, i2P2Ul_slice φ A B C y s
  simp only [i2P2Ul_slice]
  rw [← i2P2Ul_rect (g := G) hA hB hG, ← i2P1FRect_shift A,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y₇ (h7 : 0 < y₇) => ?_
  rw [← i2P1FRect_shift B, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y₈ (h8 : 0 < y₈) => ?_
  let a := y₇ + A
  let b := y₈ + B
  let q := a * b / (a + b) + C + y
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hU : i2U x w y y₇ y₈ = q * (a + b) := by
    unfold q a b A B C i2U i2LineA i2LineB i2LineC
    have hab := (add_pos ha0 hb0).ne'
    dsimp [a, b, A, B] at hab
    field_simp
    ring
  have hFU : i2F x w y y₇ y₈ / i2U x w y y₇ y₈ = 1 + y ^ 2 / q := by
    have ha : i2LineA x w y₇ = a := rfl
    have hb : i2LineB x w y₈ = b := rfl
    rw [i2F, ha, hb, hU]
    field_simp
  rw [hFU, hU, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hw'.le]
  change ENNReal.ofReal _ = ENNReal.ofReal ((1 - w) *
    (1 / (a + b) ^ 2 * (φ (q * (a + b)) (1 + y ^ 2 / q) / q ^ 2)))
  congr 1
  rw [mul_pow]
  simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
  ac_rfl

theorem i2P2Ul_measurable_slice {E : Type*} [MeasurableSpace E]
    {φ : ℝ → ℝ → ℝ} (hφ : Measurable (uncurry φ))
    {A B C y s : E → ℝ} (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hy : Measurable y) (hs : Measurable s) :
    Measurable fun p => i2P2Ul_slice φ (A p) (B p) (C p) (y p) (s p) := by
  let T : Set (E × ℝ) := {p |
    max 0 (1 - s p.1 / B p.1) < p.2 ∧ p.2 < min 1 (s p.1 / A p.1)}
  have hT : MeasurableSet T :=
    (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
  let G (p : E × ℝ) := ENNReal.ofReal
    (φ ((s p.1 + C p.1 + y p.1) * (s p.1 / (p.2 * (1 - p.2))))
      (1 + y p.1 ^ 2 / (s p.1 + C p.1 + y p.1)) / (s p.1 + C p.1 + y p.1) ^ 2)
  have hG : Measurable G :=
    ENNReal.measurable_ofReal.comp ((hφ.comp (Measurable.prodMk (by fun_prop)
      (by fun_prop))).div (by fun_prop))
  convert (ENNReal.measurable_ofReal.comp (measurable_const.div hs)).mul
    ((hG.indicator hT).lintegral_prod_right' (ν := volume (α := ℝ))) using 1
  ext p
  unfold i2P2Ul_slice
  congr 1
  rw [← lintegral_indicator measurableSet_Ioo]
  rfl

/-- The whole lower integral in simplex, parallel photon-line and angular coordinates. -/
theorem i2P2Ul_triangle {φ : ℝ → ℝ → ℝ} (hφ : Measurable (uncurry φ)) :
    ∫⁻ z in i2Dom, ENNReal.ofReal ((1 - z.2.1) *
        φ (i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
          (i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 /
            i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) /
          i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 2) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (1 - u),
        ∫⁻ y in Ioi 0, ∫⁻ s in Ioi 0,
          i2P2Ul_slice φ (u * (1 - u - v)) (v * (1 - u - v)) (u * v) y s := by
  let U (z : ℝ × ℝ × ℝ × ℝ × ℝ) := i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  let F (z : ℝ × ℝ × ℝ × ℝ × ℝ) := i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hU : Measurable U := by unfold U i2U i2LineA i2LineB i2LineC; fun_prop
  have hF : Measurable F := by unfold F i2F i2U i2LineA i2LineB i2LineC; fun_prop
  have hW : Measurable fun z => ENNReal.ofReal
      ((1 - z.2.1) * φ (U z) (F z / U z) / U z ^ 2) :=
    ENNReal.measurable_ofReal.comp (((by fun_prop : Measurable fun z :
      ℝ × ℝ × ℝ × ℝ × ℝ => 1 - z.2.1).mul
      (hφ.comp (hU.prodMk (hF.div hU)))).div (hU.pow_const 2))
  let G (u v : ℝ) := ∫⁻ y in Ioi 0, ∫⁻ s in Ioi 0,
    i2P2Ul_slice φ (u * (1 - u - v)) (v * (1 - u - v)) (u * v) y s
  have hm : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      i2P2Ul_slice φ (p.1.1.1 * (1 - p.1.1.1 - p.1.1.2))
        (p.1.1.2 * (1 - p.1.1.1 - p.1.1.2)) (p.1.1.1 * p.1.1.2) p.1.2 p.2 :=
    i2P2Ul_measurable_slice hφ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      measurable_snd
  have hG : Measurable (uncurry G) :=
    (hm.lintegral_prod_right' (ν := volume.restrict (Ioi 0))).lintegral_prod_right'
      (ν := volume.restrict (Ioi 0))
  rw [i2P1U_lint_dom hW, ← i2P1US_xw_C hG]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp only [U, F, i2P2Ul_photon hφ hx hw hy]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  congr 1 <;> ring

end QED.ThreeLoopD
