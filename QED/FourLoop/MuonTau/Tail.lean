module

public import QED.FourLoop.MuonTau.Spectrum
import QED.FourLoop.SetOne.InsertCut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Estimates for a complete pair of regulator copies, including nearly equal masses. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace QED.FourLoop.MuonTau

open Real Filter Topology MeasureTheory Set
open ChainPilot.Insert ChainProof.SetAKS
open QFT.Corner (J μ Has mass rhoRoot sigma one_has inside)

variable {q a b c d m A B K : ℝ}

/-- Here a is the smaller squared regulator mass divided by the squared block mass. -/
def remainderRate (a : ℝ) : ℝ := (409 + 2 * log a) / √a

theorem remainderRate_zero : Tendsto remainderRate atTop (𝓝 0) := by
  have h := decay.div_const 408
  rw [zero_div] at h
  refine h.congr' (.of_forall fun s => ?_)
  rw [tail, remainderRate, div_right_comm, mul_div_cancel_left₀ _ (by norm_num : (408 : ℝ) ≠ 0)]

private theorem amplitude_has (ha : 1 ≤ a) (hq : 0 ≤ q) :
    Has μ (fun v => profile a v * (q / (q + a * mass v))) (amplitude a q) := by
  have hp := zero_lt_one.trans_le ha
  have ht : -4 < q / a := by linarith [div_nonneg hq hp.le]
  have h₁ : IntervalIntegrable (fun v => ksSpecKer (q / a) v * Chain.ksRho v) volume 0 1 :=
    (ksS_intervalIntegrable_ksKer ht).congr fun v _ => ksS_ksKer_eq _ _
  have hi : IntervalIntegrable
      (fun v => ksSpecKer (q / a) v * ksSpecRho (log a) v) volume 0 1 := by
    refine (h₁.sub ((ksS_intervalIntegrable_ksDmSpec ht).const_mul (3 / 4 * log a))).congr ?_
    intro v _
    simp only [ksSpecRho]
    ring
  have h : Has μ (fun v => ksSpecKer (q / a) v * ksSpecRho (log a) v) (amplitude a q) := by
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi, ?_⟩
    rw [amplitude, ksS_piHat4_sub_ksDm_eq ht, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    rfl
  refine h.of_ae (inside.mono fun v hv => ?_) rfl
  dsimp only
  rw [profile_spec a hv, ksSpecKer, mass]
  have h : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  field_simp

private theorem amplitude_bound (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 1 + c + d = 0) (hm : 1 + c * a + d * b = 0) (hq : 0 ≤ q) :
    |c * amplitude a q + d * amplitude b q| ≤ √q * remainderRate a := by
  have hr : Has μ rhoRoot (∫ v, rhoRoot v ∂μ) := ⟨spectral_size.1, rfl⟩
  have hi := (((hr.mul 2).add (one_has.mul (2 * log a + 1))).mul (√q)).div (√a)
  have hj := ((amplitude_has ha hq).mul c).add ((amplitude_has (ha.trans hab) hq).mul d)
  rw [← hj.2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi.1 ?_).trans (hi.2.trans_le ?_)
  · filter_upwards [inside] with v hv
    rw [Real.norm_eq_abs, mul_one]
    have hv₀ : 0 < mass v := lt_of_lt_of_le (by norm_num) (QFT.Corner.mass_lower hv)
    have hl := Real.log_nonneg ha
    refine (signed_resolvent ha hab hc hm hq hv).trans ?_
    refine (mul_le_mul_of_nonneg_left (ratio_half hq (zero_lt_one.trans_le ha) hv₀)
      (by positivity : 0 ≤ 2 * |sigma v| + (2 * log a + 1))).trans ?_
    rw [show (2 * |sigma v| + (2 * log a + 1)) * (√q / (√a * √(mass v))) =
      √q * ((2 * |sigma v| + (2 * log a + 1)) / √(mass v)) / √a by
        simp only [div_eq_mul_inv, mul_inv]; ring]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    rw [add_div, mul_div_assoc, rhoRoot]
    exact add_le_add le_rfl (div_le_self (by positivity) (mass_one hv))
  · rw [remainderRate, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [spectral_size.2]) (by positivity)) (by positivity)

private theorem Pair.scale (h : Pair m A B c d) (hm : 0 < m) :
    1 ≤ A ^ 2 / m ^ 2 ∧ 1 ≤ B ^ 2 / m ^ 2 ∧ 1 + c * (A ^ 2 / m ^ 2) + d * (B ^ 2 / m ^ 2) = 0 := by
  refine ⟨(one_le_div (by positivity)).mpr (pow_le_pow_left₀ hm.le h.first.le 2),
    (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hm.le h.second.le 2), ?_⟩
  field_simp
  linarith only [h.mass]

/-- A one-loop error bound independent of the sizes of the two coefficients. -/
theorem Pair.errorP (h : Pair m A B c d) (hm : 0 < m) (hK : 0 ≤ K) :
    |c * spaceP m A K + d * spaceP m B K| ≤ spaceP m A K + spaceP m B K := by
  obtain ⟨ha, hb, hs⟩ := h.scale hm
  have hu := ChainProof.SetCRegDisp.abs_pvComb_piHat
    (div_nonneg hK (sq_nonneg m)) ha hb h.charge hs
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hm.ne'),
    div_div_div_cancel_right₀ (pow_ne_zero 2 hm.ne')] at hu
  exact hu

/-- The logarithmic mismatch term decouples even for independent, arbitrarily
close regulator masses. No estimate on an individual PV coefficient is used. -/
theorem Pair.errorQ (h : Pair m A B c d) (hm : 0 < m) (hK : 0 ≤ K) :
    |c * spaceQ m A K + d * spaceQ m B K| ≤
      √(K / m ^ 2) * remainderRate (min (A ^ 2 / m ^ 2) (B ^ 2 / m ^ 2)) := by
  obtain ⟨ha, hb, hs⟩ := h.scale hm
  have hp := div_nonneg hK (sq_nonneg m)
  have he (M : ℝ) : spaceQ m M K = amplitude (M ^ 2 / m ^ 2) (K / m ^ 2) := by
    rw [amplitude, div_div_div_cancel_right₀ (pow_ne_zero 2 hm.ne')]
    rfl
  rw [he A, he B]
  rcases le_total (A ^ 2 / m ^ 2) (B ^ 2 / m ^ 2) with hab | hba
  · rw [min_eq_left hab]
    exact amplitude_bound ha hab h.charge hs hp
  · rw [min_eq_right hba, add_comm]
    exact amplitude_bound hb hba (by linarith only [h.charge]) (by linarith only [hs]) hp

end QED.FourLoop.MuonTau

end

end
