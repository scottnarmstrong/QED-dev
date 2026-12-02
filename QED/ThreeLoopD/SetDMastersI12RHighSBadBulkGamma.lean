/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkPrefactor
public import QED.Polylog.Zeta5
import QED.ThreeLoopD.SetDMastersI12RHighSBadElementaryJetGamma
import QED.ThreeLoopD.SetDMastersI12RHighPt
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Set (d), master I₁₂: Taylor coefficients of the bulk gamma factors

The two gamma factors reduce to the same balanced ratio, with
different regulator scalings and elementary prefactors.
-/

public section

open Set Filter Complex QED.Polylog
open scoped Topology

namespace QED.ThreeLoopD

/-- Taylor coefficients of the balanced gamma ratio through order five. -/
@[expose] noncomputable def i12HSBadBulkGammaCoeff (j : ℕ) : ℝ :=
  match j with
  | 0 => 1
  | 2 => -2 * Real.pi ^ 2 / 3
  | 3 => 16 * zeta3
  | 4 => -2 * Real.pi ^ 4 / 5
  | 5 => 192 * zeta5 - 32 * Real.pi ^ 2 * zeta3 / 3
  | _ => 0

theorem analyticAt_i12HSBadGammaBB : AnalyticAt ℂ i12HSBadGammaBB 0 := by
  obtain ⟨R, hR, he⟩ := i12HSBadGamma_BB_quintic
  have hA : AnalyticAt ℂ (fun e =>
      1 + (-2 * (Real.pi : ℂ) ^ 2 / 3) * e ^ 2 + (16 * (zeta3 : ℂ)) * e ^ 3 +
      (-2 * (Real.pi : ℂ) ^ 4 / 5) * e ^ 4 +
      (192 * (zeta5 : ℂ) - 32 * (Real.pi : ℂ) ^ 2 * (zeta3 : ℂ) / 3) * e ^ 5 +
      e ^ 6 * R e) 0 := by fun_prop
  exact hA.congr he.symm

theorem i12HSBadCoeff_gammaBB {j : ℕ} (hj : j < 6) :
    i12HSBadCoeff i12HSBadGammaBB j = (i12HSBadBulkGammaCoeff j : ℂ) := by
  obtain ⟨R, hR, he⟩ := i12HSBadGamma_BB_quintic
  refine i12HSBadCoeff_eq_of_expansion (a := fun j => (i12HSBadBulkGammaCoeff j : ℂ))
    hR hj (he.mono fun e hh => hh.trans ?_)
  simp [Finset.sum_range_succ, i12HSBadBulkGammaCoeff]

private theorem i12HSBadKBaseNormalized_near {e : ℂ} (h0 : -(1 / 4) < e.re) :
    i12HSBadKBaseNormalized e = (2 : ℂ) ^ (4 * e) / 4 * i12HSBadGammaBB e := by
  have hhalf : Gamma (1 / 2) = ↑(√Real.pi) := by
    rw [Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    push_cast
    ring_nf
  have h := Gamma_mul_Gamma_add_half (1 / 2 + 2 * e)
  rw [show (1 / 2 : ℂ) + 2 * e + 1 / 2 = 1 + 2 * e by ring,
    show (2 : ℂ) * (1 / 2 + 2 * e) = 1 + 4 * e by ring,
    show (1 : ℂ) - (1 + 4 * e) = -(4 * e) by ring, cpow_neg, ← hhalf] at h
  have hA := Gamma_ne_zero_of_re_pos (s := 1 / 2 + 2 * e) (by simp; linarith)
  have hB := Gamma_ne_zero_of_re_pos (s := 1 + 4 * e) (by simp; linarith)
  have hC : (2 : ℂ) ^ (4 * e) ≠ 0 := by
    rw [cpow_def_of_ne_zero two_ne_zero]
    exact exp_ne_zero _
  unfold i12HSBadKBaseNormalized i12HSBadGammaBB
  apply (div_eq_iff (mul_ne_zero (by norm_num) hA)).2
  rw [div_mul_eq_mul_div]
  generalize Gamma (1 + 4 * e) = G at hB h ⊢
  generalize Gamma (1 / 2 + 2 * e) = B at hA h ⊢
  generalize (2 : ℂ) ^ (4 * e) = c at hC h ⊢
  field_simp [hC] at h
  field_simp [hB]
  linear_combination -Gamma (1 + 2 * e) * h

theorem i12HSBadKBaseNormalized_eventually :
    i12HSBadKBaseNormalized =ᶠ[𝓝 0] fun e =>
      (1 / 4 : ℂ) * (exp (((4 * Real.log 2 : ℝ) : ℂ) * e) * i12HSBadGammaBB e) := by
  have hin : ∀ᶠ e : ℂ in 𝓝 0, -(1 / 4) < e.re := by
    exact continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [hin] with e he
  rw [i12HSBadKBaseNormalized_near he, ← ofReal_ofNat (n := 2),
    i12_cpow_lin (by norm_num : (0 : ℝ) < 2)]
  have he' : (Real.log 2 : ℂ) * (4 * e) = ((4 * Real.log 2 : ℝ) : ℂ) * e := by
    push_cast
    ring
  rw [he']
  ring

theorem i12HSBadKScalar_factor (e : ℂ) :
    i12HSBadKScalar e =
      exp (((-2 * Real.log 2 : ℝ) : ℂ) * e) *
        (i12HSBadGammaBB (-(1 / 2) * e) * (1 - 2 * e)⁻¹) := by
  rw [i12HSBadKScalar, i12HSBadGammaBB, ← ofReal_ofNat (n := 2),
    i12_cpow_lin (by norm_num : (0 : ℝ) < 2)]
  simp only [ofReal_ofNat]
  rw [show (Real.log 2 : ℂ) * (-2 * e) = ((-2 * Real.log 2 : ℝ) : ℂ) * e by
    push_cast
    ring,
    show (1 : ℂ) + 2 * (-(1 / 2) * e) = 1 - e by ring,
    show (1 : ℂ) + 4 * (-(1 / 2) * e) = 1 - 2 * e by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end QED.ThreeLoopD
