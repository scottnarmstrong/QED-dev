/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadQregOuter
public import QED.ThreeLoopD.SetDMastersI12RHighSBadKModel
public import QED.ThreeLoopD.SetDMastersI12RHighSBadOuterCov
public import QED.ThreeLoopD.SetDMastersI12RHighSBadCoeffElementary
import QED.ThreeLoopD.SetDMastersI12RHighSBadKJet
import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Fubini
import QED.ThreeLoopD.SetDMastersI12RHighSParUJet

/-!
# Set (d), master I₁₂: bulk coefficients in the inverse square-root variable

The Taylor coefficients of the bulk density are preserved by the scale
substitution and the polynomial model for the regulator-cleared kernel.
-/

public section

open Set Complex MeasureTheory

namespace QED.ThreeLoopD

/-- Subtracted hypergeometric fibre in the inverse square-root variable. -/
@[expose] noncomputable def i12HSBadBulkU (x : ℝ) (ε : ℂ) : ℂ :=
  i12HSUParam ε (i12HSWofZ (i12HSBadKScale x)) - 1 / (1 - ε)

/-- Regulator-cleared bulk integrand in the scale variable. -/
@[expose] noncomputable def i12HSBadBulkCleared (m : ℕ) (x : ℝ) (ε : ℂ) : ℂ :=
  ((1 / (2 * x ^ 3) : ℝ) : ℂ) * (i12HSBadKModel m x ε *
    ((i12HSBadKScale x : ℂ) ^ (2 * ε - 1) * i12HSBadBulkU x ε))

theorem analyticAt_i12HSBadBulkU {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    AnalyticAt ℂ (i12HSBadBulkU x) 0 := by
  have hw := i12HSWofZ_nonneg (i12HSBad_KScale_pos hx).le
  have hg : AnalyticAt ℂ (fun e : ℂ => 1 / (1 - e)) 0 := by
    fun_prop (disch := norm_num)
  exact (analyticAt_i12HSUParam hw).sub hg

private theorem i12HSBadBulkCleared_coeff (m n : ℕ) (hn : n + 1 < m) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadCoeff (i12HSBadBulkCleared m x) (n + 1) =
      (1 / (2 * x ^ 3) : ℝ) •
        i12HSBadCoeff (fun e => i12HSBadQregOuter e (i12HSBadKScale x)) n := by
  let z := i12HSBadKScale x
  let K := fun e => i12HSBadKParam e z
  let U := fun e : ℂ => (z : ℂ) ^ (2 * e - 1) * i12HSBadBulkU x e
  have ha := i12HSBad_analytic_cpow_exponent (i12HSBad_KScale_pos hx)
    (f := fun e : ℂ => 2 * e - 1) (e := 0) (by fun_prop)
  have hU : AnalyticAt ℂ U 0 := ha.mul (analyticAt_i12HSBadBulkU hx)
  have hK : AnalyticAt ℂ K 0 := (i12HSBadKParam_analytic_and_jet (i12HSBad_KScale_pos hx)).1
  have hI : AnalyticAt ℂ (fun e : ℂ => e) 0 := analyticAt_id
  have heK : AnalyticAt ℂ (fun e => e * K e) 0 := hI.mul hK
  have hKU : AnalyticAt ℂ (fun e => K e * U e) 0 := hK.mul hU
  have he (j : ℕ) (hj : j < m) :
      i12HSBadCoeff (i12HSBadKModel m x) j = i12HSBadCoeff (fun e => e * K e) j := by
    unfold i12HSBadCoeff
    rw [i12HSBadKParam_cleared_iteratedDeriv m hx j hj]
  have h : i12HSBadCoeff (fun e => i12HSBadKModel m x e * U e) (n + 1) =
      i12HSBadCoeff (fun e => (e * K e) * U e) (n + 1) := by
    rw [i12HSBadCoeff_mul (analyticAt_i12HSBadKModel m hx) hU,
      i12HSBadCoeff_mul heK hU]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (by have := Finset.mem_range.mp hj; omega)]
  have heq : (fun e => (e * K e) * U e) = (fun e => e * (K e * U e)) := by
    funext e
    rw [mul_assoc]
  have hu : (fun e => K e * U e) = fun e => i12HSBadQregOuter e z := by
    funext e
    unfold K U i12HSBadQregOuter i12HSBadBulkU
    rw [← mul_assoc, mul_comm (i12HSBadKParam e z)]
  change i12HSBadCoeff (fun e => ((1 / (2 * x ^ 3) : ℝ) : ℂ) *
    (i12HSBadKModel m x e * U e)) (n + 1) = _
  rw [i12HSBadCoeff_const_mul, h, heq, i12HSBadCoeff_id_mul hKU, hu, real_smul]

/-- The absolutely integrable model density gives the bulk Taylor coefficient. -/
theorem i12HSBadBulkCleared_integral (m n : ℕ) (hn : n + 1 < m) :
    IntegrableOn (fun x => i12HSBadCoeff (i12HSBadBulkCleared m x) (n + 1)) (Ioo 0 1) ∧
      i12HSBadCoeff i12HSBadQreg n =
        ∫ x in Ioo (0 : ℝ) 1, i12HSBadCoeff (i12HSBadBulkCleared m x) (n + 1) := by
  have H := i12HSBadQreg_outer_jet n
  let F := fun z => i12HSBadCoeff (fun e => i12HSBadQregOuter e z) n
  have hi : IntegrableOn F (Ioi 0) := H.1.div_const _
  have he : i12HSBadCoeff i12HSBadQreg n = ∫ z in Ioi (0 : ℝ), F z := by
    simp only [i12HSBadCoeff, F]
    rw [H.2, integral_div]
  obtain ⟨hc, hd⟩ := i12HSBad_KScale_cov F
  have hv := fun x hx => (i12HSBadBulkCleared_coeff m n hn (x := x) hx).symm
  refine ⟨(hc.mp hi).congr_fun hv measurableSet_Ioo, ?_⟩
  rw [he, hd, setIntegral_congr_fun measurableSet_Ioo hv]

end QED.ThreeLoopD
