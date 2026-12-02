/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2PDeriv
public import QED.ThreeLoopD.SetDMastersI2Wire

/-!
# Set (d), master `I₂`: `P''(0)/2` split into three moments

`P''(0) = ∫ (1 - w) L² / 𝒰²` with `L = 4 log 𝒰 - 3 log ℱ = log 𝒰 - 3 ℓ`, `ℓ = log (ℱ / 𝒰) ≥ 0`
(`QED.ThreeLoopD.iteratedDeriv_i2PInt`). Expanding the square,

  `P''(0)/2 = T_UU / 2 - 3 T_Uℓ + 9 T_ℓℓ / 2`,

with the three moments (`QED.ThreeLoopD.i2P2UU`, `QED.ThreeLoopD.i2P2Ul`,
`QED.ThreeLoopD.i2P2ll`)

  `T_UU = ∫ (1 - w) log² 𝒰 / 𝒰²`, `T_Uℓ = ∫ (1 - w) log 𝒰 ℓ / 𝒰²`, `T_ℓℓ = ∫ (1 - w) ℓ² / 𝒰²`.

The two squares are nonnegative; once they are integrable, so is the mixed moment, since
`2 |log 𝒰 ℓ| ≤ log² 𝒰 + ℓ²`. Numerically (sector-free quadrature over `(x, w, s)` with the inner
integrals in closed form, and independent lower-dimensional forms for `T_UU` and `T_ℓℓ`)

  `T_UU = 216 ζ(5) - 6 π² ζ(3) - 9 π⁴ / 5 + 84 ζ(3)`,
  `T_Uℓ = 539 ζ(5) / 4 - 143 π² ζ(3) / 12 + 61 π⁴ / 180 - 34 ζ(3) + π² / 3 + 2 π² log 2`,
  `T_ℓℓ = 75 ζ(5) / 2 - 5 π² ζ(3) / 2 - π⁴ / 18 - 16 ζ(3) - 2 π² / 3 + 4 π² log 2`,

and these three values give `P''(0)/2 = i2P2` (`QED.ThreeLoopD.iteratedDeriv_i2PInt_two_of_values`).

## Main definitions

* `QED.ThreeLoopD.i2P2UU`, `QED.ThreeLoopD.i2P2Ul`, `QED.ThreeLoopD.i2P2ll`.

## Main results

* `QED.ThreeLoopD.i2P2_reduction`.
* `QED.ThreeLoopD.iteratedDeriv_i2PInt_two_of_values`.
-/

@[expose] public section

open MeasureTheory Set Complex

namespace QED.ThreeLoopD

/-- The integrand `(1 - w) log² 𝒰 / 𝒰²` of `T_UU`. -/
noncomputable def i2P2UU (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 - z.2.1) * Real.log (i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ^ 2 /
    i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 2

/-- The integrand `(1 - w) log 𝒰 log (ℱ / 𝒰) / 𝒰²` of `T_Uℓ`. -/
noncomputable def i2P2Ul (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 - z.2.1) * Real.log (i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) *
    Real.log (i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 /
      i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) /
    i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 2

/-- The integrand `(1 - w) log² (ℱ / 𝒰) / 𝒰²` of `T_ℓℓ`. -/
noncomputable def i2P2ll (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 - z.2.1) * Real.log (i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 /
      i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ^ 2 /
    i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 2

theorem measurableSet_i2Dom : MeasurableSet i2Dom :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioi.prod
    (measurableSet_Ioi.prod measurableSet_Ioi)))

theorem measurable_i2P2Ul : Measurable i2P2Ul := by
  unfold i2P2Ul i2F i2U i2LineA i2LineB i2LineC; fun_prop

theorem i2P2_abs_Ul_le {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hz : z ∈ i2Dom) :
    |i2P2Ul z| ≤ (i2P2UU z + i2P2ll z) / 2 := by
  obtain ⟨hU, -⟩ := i2UF_pos hz
  have hw : 0 < 1 - z.2.1 := by linarith [hz.2.1.2]
  set U := i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  set l := Real.log (i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 / U)
  have hc : 0 < (1 - z.2.1) / U ^ 2 := by positivity
  have e1 : i2P2Ul z = (1 - z.2.1) / U ^ 2 * (Real.log U * l) := by
    simp only [i2P2Ul]; ring
  have e2 : (i2P2UU z + i2P2ll z) / 2 = (1 - z.2.1) / U ^ 2 * ((Real.log U ^ 2 + l ^ 2) / 2) := by
    simp only [i2P2UU, i2P2ll]; ring
  rw [e1, e2, abs_mul, abs_of_pos hc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [abs_mul]
  nlinarith [sq_nonneg (|Real.log U| - |l|), sq_abs (Real.log U), sq_abs l]

/-- **`P''(0)/2 = T_UU / 2 - 3 T_Uℓ + 9 T_ℓℓ / 2`**, given that the two squared moments are
integrable; the mixed moment is then integrable too. -/
theorem i2P2_reduction (hUU : IntegrableOn i2P2UU i2Dom) (hll : IntegrableOn i2P2ll i2Dom) :
    IntegrableOn i2P2Ul i2Dom ∧
      iteratedDeriv 2 i2PInt 0 / 2 = (((∫ z in i2Dom, i2P2UU z) / 2 -
        3 * (∫ z in i2Dom, i2P2Ul z) + 9 / 2 * (∫ z in i2Dom, i2P2ll z) : ℝ) : ℂ) := by
  have hS := measurableSet_i2Dom
  have hUl : IntegrableOn i2P2Ul i2Dom :=
    ((hUU.add hll).div_const 2).mono' measurable_i2P2Ul.aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun z hz => by
        rw [Real.norm_eq_abs]; exact i2P2_abs_Ul_le hz)
  refine ⟨hUl, ?_⟩
  rw [iteratedDeriv_i2PInt (k := 2) le_rfl]
  have eq : EqOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => (1 - z.2.1) * i2PL z ^ 2 /
      i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ^ 2)
      (fun z => i2P2UU z - 6 * i2P2Ul z + 9 * i2P2ll z) i2Dom := fun z hz => by
    obtain ⟨hUp, hFp⟩ := i2UF_pos hz
    simp only [i2PL, i2P2UU, i2P2Ul, i2P2ll]
    rw [Real.log_div hFp.ne' hUp.ne']
    ring
  rw [setIntegral_congr_fun hS eq, integral_add (f := fun x => i2P2UU x - 6 * i2P2Ul x)
    (g := fun x => 9 * i2P2ll x) (hUU.sub (hUl.const_mul 6)) (hll.const_mul 9),
    integral_sub (f := i2P2UU) (g := fun x => 6 * i2P2Ul x) hUU (hUl.const_mul 6),
    integral_const_mul, integral_const_mul]
  push_cast
  ring

/-- **`P''(0)/2 = i2P2` from the values of the three moments.** -/
theorem iteratedDeriv_i2PInt_two_of_values (hUU : IntegrableOn i2P2UU i2Dom)
    (hll : IntegrableOn i2P2ll i2Dom)
    (vUU : ∫ z in i2Dom, i2P2UU z = 216 * QED.Polylog.zeta5 -
      6 * Real.pi ^ 2 * QED.Polylog.zeta3 - 9 / 5 * Real.pi ^ 4 + 84 * QED.Polylog.zeta3)
    (vUl : ∫ z in i2Dom, i2P2Ul z = 539 / 4 * QED.Polylog.zeta5 -
      143 / 12 * Real.pi ^ 2 * QED.Polylog.zeta3 + 61 / 180 * Real.pi ^ 4 -
      34 * QED.Polylog.zeta3 + Real.pi ^ 2 / 3 + 2 * Real.pi ^ 2 * Real.log 2)
    (vll : ∫ z in i2Dom, i2P2ll z = 75 / 2 * QED.Polylog.zeta5 -
      5 / 2 * Real.pi ^ 2 * QED.Polylog.zeta3 - Real.pi ^ 4 / 18 - 16 * QED.Polylog.zeta3 -
      2 * Real.pi ^ 2 / 3 + 4 * Real.pi ^ 2 * Real.log 2) :
    iteratedDeriv 2 i2PInt 0 / 2 = i2P2 := by
  rw [(i2P2_reduction hUU hll).2, vUU, vUl, vll, i2P2_eq]
  push_cast
  ring

end QED.ThreeLoopD
