/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkCore
public import QED.ThreeLoopD.SetDMastersI12RHighSBadUScale
import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Fubini
import QED.ThreeLoopD.SetDMastersI12RHighSParUJet
import Mathlib.Tactic.IntervalCases

/-!
# Set (d), master I₁₂: real bulk Taylor density

The constant term of the bulk core cancels, so coefficients through
order three require only the three known hypergeometric coefficients.
-/

public section

open Set Complex MeasureTheory

namespace QED.ThreeLoopD

/-- The three hypergeometric subtraction coefficients used in the bulk. -/
@[expose] noncomputable def i12HSBadBulkUCoeff (x : ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => i12HSBadUScaleC0 x
  | 1 => i12HSBadUScaleC1 x
  | 2 => i12HSBadUScaleC2 x
  | _ => 0

/-- The real inverse square-root density of the bulk Taylor coefficient. -/
@[expose] noncomputable def i12HSBadBulkScaleDensity (n : ℕ) (x : ℝ) : ℝ :=
  i12HSBadBulkRational x * ∑ i ∈ Finset.range n, i12HSBadBulkUCoeff x i *
    ∑ j ∈ Finset.range (n - i + 1), 2 ^ j * i12HSBadBulkCoreCoeff x (n - i - j)

private theorem i12HSBadCoeff_bulkU {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : n < 3) :
    i12HSBadCoeff (i12HSBadBulkU x) n = (i12HSBadBulkUCoeff x n : ℂ) := by
  let w := i12HSWofZ (i12HSBadKScale x)
  have hw : 0 ≤ w := i12HSWofZ_nonneg (i12HSBad_KScale_pos hx).le
  have ha := analyticAt_i12HSUParam hw
  have hb : AnalyticAt ℂ (fun e : ℂ => (1 - 1 * e)⁻¹) 0 := by
    fun_prop (disch := norm_num)
  have he : i12HSBadBulkU x = fun e => i12HSUParam e w - (1 - 1 * e)⁻¹ := by
    funext e
    simp [i12HSBadBulkU, w, one_div]
  rw [he, i12HSBadCoeff_sub ha hb, i12HSBadCoeff_geom, one_pow, i12HSBadCoeff,
    iteratedDeriv_i12HSUParam hw, mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero)]
  rw [← ofReal_one, ← ofReal_sub]
  obtain ⟨h0, h1, h2⟩ := i12HSBad_U_scale_coeffs hx
  have H : i12HSU n w - 1 = i12HSBadBulkUCoeff x n := by
    interval_cases n
    · exact h0
    · exact h1
    · exact h2
  rw [H]

private theorem analyticAt_i12HSBadBulkGeom :
    AnalyticAt ℂ (fun e : ℂ => (1 - 2 * e)⁻¹) 0 := by
  fun_prop (disch := norm_num)

private theorem i12HSBadCoeff_bulkGeomCore (x : ℝ) {n : ℕ} (hn : n < 4) :
    i12HSBadCoeff (fun e => (1 - 2 * e)⁻¹ * i12HSBadBulkCore x e) (n + 1) =
      ((∑ j ∈ Finset.range (n + 1), 2 ^ j * i12HSBadBulkCoreCoeff x (n - j) : ℝ) : ℂ) := by
  rw [i12HSBadCoeff_mul_succ_of_zero analyticAt_i12HSBadBulkGeom (analyticAt_i12HSBadBulkCore x)
    (i12HSBadBulkCore_zero x)]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show n + 1 - j = (n - j) + 1 by omega, i12HSBadCoeff_geom,
    i12HSBadCoeff_bulkCore_succ x (by omega : n - j < 4)]

theorem i12HSBadCoeff_bulkScale {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : n < 4) :
    i12HSBadCoeff (i12HSBadBulkCleared 5 x) (n + 1) = (i12HSBadBulkScaleDensity n x : ℂ) := by
  let V := fun e => (1 - 2 * e)⁻¹ * i12HSBadBulkCore x e
  have hV : AnalyticAt ℂ V 0 := analyticAt_i12HSBadBulkGeom.mul (analyticAt_i12HSBadBulkCore x)
  have hV0 : V 0 = 0 := by simp [V, i12HSBadBulkCore_zero]
  have hV1 : i12HSBadCoeff V 1 = 0 := by
    apply (i12HSBadCoeff_bulkGeomCore x (n := 0) (by decide)).trans
    simp [i12HSBadBulkCoreCoeff_zero hx]
  have h := (i12HSBadBulkCleared_eventually hx).iteratedDeriv_eq (n + 1)
  have h' := congrArg (· / ((n + 1).factorial : ℂ)) h
  change i12HSBadCoeff (i12HSBadBulkCleared 5 x) (n + 1) =
    i12HSBadCoeff (fun e => (i12HSBadBulkRational x : ℂ) * (i12HSBadBulkU x e * V e)) (n + 1) at h'
  rw [h', i12HSBadCoeff_const_mul,
    i12HSBadCoeff_mul_succ_of_zero (analyticAt_i12HSBadBulkU hx) hV hV0,
    Finset.sum_range_succ, show n + 1 - n = 1 by omega, hV1, mul_zero, add_zero]
  unfold i12HSBadBulkScaleDensity
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [i12HSBadCoeff_bulkU hx (by omega : i < 3), show n + 1 - i = (n - i) + 1 by omega]
  change _ * i12HSBadCoeff (fun e => (1 - 2 * e)⁻¹ * i12HSBadBulkCore x e) (n - i + 1) = _
  rw [i12HSBadCoeff_bulkGeomCore x (by omega : n - i < 4)]
  push_cast
  rfl

/-- The normalized bulk coefficient is the integral of the real HPL density. -/
theorem i12HSBadBulkScale_integral {n : ℕ} (hn : n < 4) :
    IntegrableOn (i12HSBadBulkScaleDensity n) (Ioo 0 1) ∧
      i12HSBadCoeff i12HSBadQreg n =
        ((∫ x in Ioo (0 : ℝ) 1, i12HSBadBulkScaleDensity n x) : ℂ) := by
  obtain ⟨hi, hv⟩ := i12HSBadBulkCleared_integral 5 n (by omega)
  have he := fun x hx => i12HSBadCoeff_bulkScale (x := x) hx hn
  refine ⟨IntegrableOn.iff_ofReal.mpr (hi.congr_fun he measurableSet_Ioo), ?_⟩
  rw [hv, setIntegral_congr_fun measurableSet_Ioo he, integral_complex_ofReal]

end QED.ThreeLoopD
