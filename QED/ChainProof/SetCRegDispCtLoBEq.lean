/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegDispCtLo
public import QED.ChainProof.SetCRegDispCtLoBXV
import QED.ChainProof.SetCRegDispCtLoBFixIn
import QED.ChainProof.SetCRegDispCtLoBFixOut
import QED.ChainProof.SetCRegDispCtLoBCurve
import QED.ChainProof.SetCRegDispCtLoBCO
import QED.ChainProof.SetCRegDispCtLoBZeroJ
import QED.WickModel.PhotonCounterterm

/-!
# The mass part of the set (c) counterterm

The fixed-transfer value identifies the even-quotient limit of the bubble counterterm.
The vacuum-polarization logarithm cancels against the photon counterterm at zero momentum.
The remaining spectral term gives the mass-part kernel of
`QED/ChainProof/SetCRegDispCtLo.lean`.
-/

public section

open Complex Real Set Filter Topology MeasureTheory
open QED.WickModel (Params vacuumPolarizationLoop vacuumPolarizationLoop_zero)
open QED.ChainProof.SetAPauli (regParams)
open QED.ChainProof.SetCPauli
open QED.OneLoop.VertexLimit (kappa)
open QED.TwoLoop.VPHalfAtAssembly (cOne logSum)
open QED.Integration (feynmanMeasure)

namespace QED.ChainProof.CtLoB

open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit

/-- The canonical zero-transfer value equals the limit of the fixed-transfer spectral formula. -/
theorem cb01Zero_eq_cbZeroVal (Q : Params) (hδ : Q.δ₂ = 0) (hm : 0 < Q.m) (hM₁ : Q.m < Q.M₁)
    (hM₂ : Q.m < Q.M₂) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) (hPV₁ : 1 + Q.c₁ + Q.c₂ = 0)
    (hPV₂ : Q.m ^ 2 + Q.c₁ * Q.M₁ ^ 2 + Q.c₂ * Q.M₂ ^ 2 = 0) (d : Fin 2) :
    QED.ChainProof.SetCPauli.cb01Zero Q hm hmγ hΛ hM₁.le hM₂.le Q.m d = cbZeroVal Q d := by
  let S := fun u => pauliNum Q.m (curveMomentum Q.m u) (restMomentum Q.m)
    (cbLimQ Q d (curveMomentum Q.m u) (restMomentum Q.m))
  refine tendsto_nhds_unique (tendsto_evenQuot_cbLimQ Q hm hmγ hΛ hM₁.le hM₂.le d)
    (tendsto_evenQuot_cbFixValV Q hm hmγ hΛ hM₁.le hM₂.le d S ?_)
  intro u hu hu0
  let p' := curveMomentum Q.m u
  let p := restMomentum Q.m
  have hp' : Minkowski.dot p' p' = -Q.m ^ 2 := dot_curveMomentum Q.m hu
  have hp : Minkowski.dot p p = -Q.m ^ 2 := dot_restMomentum
  have hs : Minkowski.dot (p' - p) (p' - p) = curveQ Q.m u := dot_curveMomentum_sub Q.m hu
  have hq : 0 < Minkowski.dot (p' - p) (p' - p) := hs.symm ▸ curveQ_pos Q.m hm hu hu0
  have h₁ : Q.m ^ 2 ≤ Q.M₁ ^ 2 := pow_le_pow_left₀ hm.le hM₁.le 2
  have h₂ : Q.m ^ 2 ≤ Q.M₂ ^ 2 := pow_le_pow_left₀ hm.le hM₂.le 2
  change pauliNum Q.m p' p (cbLimQ Q d p' p) = _
  fin_cases d
  · change pauliNum Q.m p' p (cbLimQ Q 0 p' p) = cbFixValV Q 0 (curveQ Q.m u)
    rw [pauliNum_cbLimQ_in Q hδ hm hM₁ hM₂ hmγ hΛ hPV₁ hPV₂ hp'
      (curveMomentum_pos hm hu) hq, hs]
    exact cbFixValX_eq_V Q hm hmγ hΛ hM₁.le hM₂.le (curveQ_nonneg Q.m hu) 0
  · change pauliNum Q.m p' p (cbLimQ Q 1 p' p) = cbFixValV Q 1 (curveQ Q.m u)
    have hsr : Minkowski.dot (p - p') (p - p') = curveQ Q.m u := (dot_sub_comm p p').trans hs
    have hqr : 0 < Minkowski.dot (p - p') (p - p') := hsr.symm ▸ curveQ_pos Q.m hm hu hu0
    rw [pauliNum_cbLimQ_swap Q hm hmγ hΛ h₁ h₂ hp' hp hq 1,
      pauliNum_cbLimQ_out Q hδ hm hM₁ hM₂ hmγ hΛ hPV₁ hPV₂ hp'
        (curveMomentum_pos hm hu) hqr, hsr]
    exact cbFixValX_eq_V Q hm hmγ hΛ hM₁.le hM₂.le (curveQ_nonneg Q.m hu) 1

end QED.ChainProof.CtLoB

namespace QED.ChainProof.SetCRegDisp

open QED.ChainProof.CtLoB

private theorem cOne_logSum_zero_eq (Q : Params) :
    cOne Q * (1 / 6) * logSum Q 0 = (vacuumPolarizationLoop Q 0 : ℂ) := by
  have hL : logSum Q 0 = ((∑ f, Q.loopCoeff f * Real.log (Q.mass f ^ 2) : ℝ) : ℂ) := by
    simp only [logSum, ofReal_sum, ofReal_mul, ofReal_zero, zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Complex.ofReal_log (sq_nonneg _)]
  rw [hL, cOne, vacuumPolarizationLoop_zero]
  push_cast
  ring

private theorem kappa_eq_real_hB (e : ℝ) :
    kappa e = ((e ^ 3 / (16 * π ^ 4) : ℝ) : ℂ) := by
  rw [kappa, one_div, Complex.inv_I, ofReal_div]
  push_cast
  have hI : I ^ 3 * (-I) ^ 3 = 1 := by rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  rw [mul_pow, mul_right_comm (I ^ 3), hI, one_mul]
  ring

private theorem glue_mass_hB (e m b ρ B J W : ℝ) (hm : m ≠ 0) :
    I * (-(((-b) * m : ℝ) : ℂ)) *
      (I * ((π ^ 2 / 6 : ℝ) : ℂ) * (4 * kappa e * (64 * (m : ℂ) ^ 6))) *
      ((B : ℂ) * (I * (ρ : ℂ)) * (J : ℂ) +
        3 * (I * ((e ^ 2 / (2 * π ^ 2) : ℝ) : ℂ)) * ((m ^ 2)⁻¹ * W : ℝ)) +
      2 * (-(((-b) * ρ / 2 * B : ℝ) : ℂ) *
        (I * ((π ^ 2 / 6 : ℝ) : ℂ) * (4 * kappa e) * (64 * (m : ℂ) ^ 7)) * (J : ℂ)) =
    64 * (e : ℂ) * (m : ℂ) ^ 5 * (-I * ((e ^ 4 / (16 * π ^ 4) * b * W : ℝ) : ℂ)) := by
  rw [kappa_eq_real_hB]
  push_cast
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hπC := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The zero-transfer numerator after adding both photon-counterterm placements. -/
theorem cbLoB_num_eq {P₀ : Params} {M₁ M₂ c₁ c₂ mγ Λ : ℝ} {D : RegCt} {s : ℝ × ℝ × ℝ}
    (hA : SetCAdm P₀ M₁ M₂ c₁ c₂ mγ Λ D s) (k : Fin 5) (hk : k < 2) (hm : 0 < P₀.m)
    (hmγ : 0 < mγ) (hΛ : 0 < Λ) (hM₁ : P₀.m ≤ M₁) (hM₂ : P₀.m ≤ M₂) :
    cb01Zero (cbBParams (cbParams P₀ M₁ M₂ c₁ c₂ mγ Λ D s 0)) hm hmγ hΛ hM₁ hM₂ P₀.m
        (if k = 0 then 1 else 0) +
      2 * (if k = 0 then cdOutZero (cbBParams (cdParams P₀ M₁ M₂ c₁ c₂ mγ Λ D s))
        else cdInZero (cbBParams (cdParams P₀ M₁ M₂ c₁ c₂ mγ Λ D s))) =
      64 * (P₀.e : ℂ) * (P₀.m : ℂ) ^ 5 * cbLoW P₀ M₁ M₂ c₁ c₂ mγ Λ := by
  obtain ⟨hM₁', hM₂', hPV₁, hPV₂, _, _, _, _, _, _⟩ := id hA
  let Q := cbBParams (cbParams P₀ M₁ M₂ c₁ c₂ mγ Λ D s 0)
  let d : Fin 2 := if k = 0 then 1 else 0
  let J : ℝ := ∫ z, (undKernJ Q.m 0 1 (phMs Q) z - 2 * Q.m ^ 2 * dblKernJ Q.m 0 1 (phMs Q) d z)
    ∂feynmanMeasure
  let Qd := cbBParams (cdParams P₀ M₁ M₂ c₁ c₂ mγ Λ D s)
  let R := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ
  have hon := setCAdm_onShell_zero hA
  have hdm : Q.δm = -cb01B P₀ mγ Λ := by
    change P₀.e ^ 2 * D.dm (.inl 0) 0 - P₀.e ^ 2 * D.d₂ (.inl 0) 0 = _
    rw [hon.1, hon.2, cb01B, neg_sub]
  have hdm' : Qd.δm = Q.δm := rfl
  have hd3 : Qd.δ₃ = vacuumPolarizationLoop R 0 := by
    change P₀.e ^ (2 * (0 + 1)) * D.d₃ 0 = _
    simpa only [Nat.add_zero, Nat.zero_add, Nat.mul_one] using setCAdm_d3_zero hA
  have hkCases : k = 0 ∨ k = 1 := by
    have h : k.val < 2 := hk
    have hk' : k.val = 0 ∨ k.val = 1 := by omega
    exact hk'.imp (fun h => Fin.ext h) fun h => Fin.ext h
  have hCDval : (if k = 0 then cdOutZero Qd else cdInZero Qd) =
      undZeroVal Qd + cdZeroVal Qd d := by
    rcases hkCases with rfl | rfl
    · simpa only [d, ite_eq_left rfl, ite_true] using cdOutZero_eq Qd rfl hm hmγ hΛ
    · have h10 : (1 : Fin 5) ≠ 0 := by decide
      simpa only [d, ite_eq_right h10] using cdInZero_eq Qd rfl hm hmγ hΛ
  have hJ : (∫ y in (0 : ℝ)..1, 6 * y *
      deriv (fun K => K ^ 2 * phf (phMs Qd) K) (radKY Qd.m y)) = J :=
    (integral_combJ_zero_deriv (m := Qd.m) hm (phMs_pos Qd hmγ hΛ) d (j := 1) (by decide)).symm
  have hCD : (if k = 0 then cdOutZero Qd else cdInZero Qd) =
      -((Q.δm * vacuumPolarizationLoop R 0 / 2 * (Λ ^ 2 - mγ ^ 2) ^ 2 : ℝ) : ℂ) *
        (I * ((π ^ 2 / 6 : ℝ) : ℂ) * (4 * kappa P₀.e) * (64 * (P₀.m : ℂ) ^ 7)) * (J : ℂ) := by
    rw [hCDval, undZeroVal_add_cdZeroVal Qd rfl hm hmγ hΛ, hJ, hdm', hd3]
    rfl
  have hL : cOne Q * (1 / 6) * logSum Q 0 = (vacuumPolarizationLoop R 0 : ℂ) :=
    cOne_logSum_zero_eq Q
  have hSreal : (∑ f : Fin 3, Q.loopCoeff f * specFlavourW Q.m (Q.mass f) Q.mγ Q.Λ 0 d) =
      (P₀.m ^ 2)⁻¹ * cbLoWSum P₀ M₁ M₂ c₁ c₂ mγ Λ := by
    have hmass : ∀ f, 0 < Q.mass f := by
      intro f
      fin_cases f
      · exact hm
      · exact hm.trans_le hM₁
      · exact hm.trans_le hM₂
    have hspec (f : Fin 3) : specFlavourW Q.m (Q.mass f) Q.mγ Q.Λ 0 d =
        (Q.m ^ 2)⁻¹ * vpFlavourW (Q.mass f / Q.m) (Q.mγ / Q.m) (Q.Λ / Q.m) :=
      specFlavourW_zero_eq (m := Q.m) hm (hmass f) hmγ hΛ d
    simp only [hspec]
    change (∑ f : Fin 3, Q.loopCoeff f * ((Q.m ^ 2)⁻¹ *
      vpFlavourW (Q.mass f / Q.m) (Q.mγ / Q.m) (Q.Λ / Q.m))) = _
    have hf : ∀ f : Fin 3, Q.loopCoeff f * ((Q.m ^ 2)⁻¹ *
        vpFlavourW (Q.mass f / Q.m) (Q.mγ / Q.m) (Q.Λ / Q.m)) =
        (Q.m ^ 2)⁻¹ * (Q.loopCoeff f * vpFlavourW (Q.mass f / Q.m) (Q.mγ / Q.m) (Q.Λ / Q.m)) :=
      fun f => mul_left_comm _ _ _
    simp only [hf, ← Finset.mul_sum]
    congr 1
    simp only [cbLoWSum, Fin.sum_univ_three]
    change 1 * vpFlavourW (P₀.m / P₀.m) (mγ / P₀.m) (Λ / P₀.m) +
      c₁ * vpFlavourW (M₁ / P₀.m) (mγ / P₀.m) (Λ / P₀.m) +
      c₂ * vpFlavourW (M₂ / P₀.m) (mγ / P₀.m) (Λ / P₀.m) = _
    rw [div_self hm.ne', one_mul]
  have hS : (∑ f : Fin 3, (Q.loopCoeff f : ℂ) *
      (specFlavourW Q.m (Q.mass f) Q.mγ Q.Λ 0 d : ℂ)) =
      (((P₀.m ^ 2)⁻¹ * cbLoWSum P₀ M₁ M₂ c₁ c₂ mγ Λ : ℝ) : ℂ) := by
    exact_mod_cast hSreal
  change cb01Zero Q hm hmγ hΛ hM₁ hM₂ P₀.m d +
    2 * (if k = 0 then cdOutZero Qd else cdInZero Qd) = _
  have hCB : cb01Zero Q hm hmγ hΛ hM₁ hM₂ P₀.m d = cbZeroVal Q d :=
    cb01Zero_eq_cbZeroVal Q rfl hm hM₁' hM₂' hmγ hΛ hPV₁ hPV₂ d
  rw [hCB, cbZeroVal]
  change I * (-((Q.δm * Q.m : ℝ) : ℂ)) *
    (I * ((π ^ 2 / 6 : ℝ) : ℂ) * (4 * kappa Q.e * (64 * (Q.m : ℂ) ^ 6))) *
    ((((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ) * (I * cOne Q * (1 / 6) * logSum Q 0) * (J : ℂ) +
      3 * (I * cOne Q) * ∑ f : Fin 3, (Q.loopCoeff f : ℂ) *
        (specFlavourW Q.m (Q.mass f) Q.mγ Q.Λ 0 d : ℂ)) +
    2 * (if k = 0 then cdOutZero Qd else cdInZero Qd) = _
  rw [hCD, hdm, cbLoW, hS]
  have hi : I * cOne Q * (1 / 6) * logSum Q 0 = I * (vacuumPolarizationLoop R 0 : ℂ) := by
    calc
      _ = I * (cOne Q * (1 / 6) * logSum Q 0) := by ring
      _ = _ := congrArg (I * ·) hL
  rw [hi, cOne]
  exact glue_mass_hB P₀.e P₀.m (cb01B P₀ mγ Λ) (vacuumPolarizationLoop R 0)
    ((Λ ^ 2 - mγ ^ 2) ^ 2) J (cbLoWSum P₀ M₁ M₂ c₁ c₂ mγ Λ) hm.ne'

/-- The mass part identity of set (c). -/
theorem cbLoBEq (P₀ : Params) : CBLoBEq P₀ := by
  intro M₁ M₂ c₁ c₂ mγ Λ D s hA k hk
  obtain ⟨hM₁, hM₂, -, -, hmγ, hΛ, -, hm2, -, -⟩ := id hA
  have hm : 0 < P₀.m := by linarith
  rw [cbLoB, dite_eq_left ⟨hm, hmγ, hΛ, hM₁.le, hM₂.le⟩,
    cbLoB_num_eq hA k hk hm hmγ hΛ hM₁.le hM₂.le]
  by_cases he : P₀.e = 0
  · simp [he, cbLoW]
  · have hden : 64 * (P₀.e : ℂ) * (P₀.m : ℂ) ^ 5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr he))
        (pow_ne_zero _ (ofReal_ne_zero.mpr hm.ne'))
    exact mul_div_cancel_left₀ _ hden

end QED.ChainProof.SetCRegDisp
