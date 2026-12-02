/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegDispCtLoBXV
public import QED.ChainProof.SetCRegDispCtLoBLim
import QED.ChainProof.SetCRegDispCtLoBAsmL
import QED.ChainProof.SetCRegDispCtLoBLng
import QED.TwoLoop.VPHalfAtAssemblyLimit

/-!
# Fixed-transfer value for the incoming bubble counterterm

At positive momentum transfer, the fixed-regulator integral splits into the main assembly
terms, an explicitly regulator-suppressed doubled term, and the longitudinal remainder.
The limit selects the main terms and gives the fixed-transfer value in the bubble parameter.
-/

public section

open Complex Filter Topology MeasureTheory
open QED.WickModel (Params)
open QED.OneLoop (energyFirstIntegral)

namespace QED.ChainProof.CtLoB

open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested
open QED.TwoLoop.VPHalfAtAssembly (cOne logSum efi_sub ev_pos_le_one)
open QED.ChainProof.SetCPauli (mergeC)

/-- The zero-regulator Pauli numerator at fixed transfer with the incoming momentum at rest. -/
theorem pauliNum_cbLimQ_in (Q : Params) (hδ : Q.δ₂ = 0) (hm : 0 < Q.m) (hM₁ : Q.m < Q.M₁)
    (hM₂ : Q.m < Q.M₂) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) (hPV₁ : 1 + Q.c₁ + Q.c₂ = 0)
    (hPV₂ : Q.m ^ 2 + Q.c₁ * Q.M₁ ^ 2 + Q.c₂ * Q.M₂ ^ 2 = 0) {p' : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -Q.m ^ 2) (hp0' : 0 < p' 0)
    (hq : 0 < Minkowski.dot (p' - restMomentum Q.m) (p' - restMomentum Q.m)) :
    pauliNum Q.m p' (restMomentum Q.m) (cbLimQ Q 0 p' (restMomentum Q.m)) =
      cbFixValX Q 0 (Minkowski.dot (p' - restMomentum Q.m) (p' - restMomentum Q.m)) := by
  let p := restMomentum Q.m
  have hp : Minkowski.dot p p = -Q.m ^ 2 := dot_restMomentum
  have hp0 : 0 < p 0 := restMomentum_pos hm
  let s := Minkowski.dot (p' - p) (p' - p)
  let b : ℂ := -((Q.δm * Q.m : ℝ) : ℂ)
  let c : ℂ := mergeC Q.m Q.δ₂ Q.δm
  let B : ℂ := (((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ)
  let U := asmH Q (undV (undChain Q.e Q.m 0 p' p) Q.m (phMs Q) p' p)
  let V := asmH Q (dblV (undChain Q.e Q.m 0 p' p) Q.m (phMs Q) 0 p' p)
  let W := asmH Q (dblV (pauliChain Q.e Q.m p' p) Q.m (phMs Q) 0 p' p)
  let G := cbLng0 Q p' p
  let a : ℝ → ℂ := fun ε => (ε : ℂ) * I
  let A := fun ε k => -I * B * (b * U ε k + b * a ε * V ε k + c * W ε k)
  let P (ε : ℝ) : Params := { Q with ε := ε }
  have h₁ : Q.m ^ 2 ≤ Q.M₁ ^ 2 := pow_le_pow_left₀ hm.le hM₁.le 2
  have h₂ : Q.m ^ 2 ≤ Q.M₂ ^ 2 := pow_le_pow_left₀ hm.le hM₂.le 2
  have hdec {ε : ℝ} (hε : 0 < ε) :
      cbPO (P ε) 0 p' p = fun k => A ε k - b * chainC Q.e * G ε k := by
    funext k
    exact cbPO_zero_dec (P := P ε) hε hδ hm.ne' hp' hp hq k
  have hfixed {ε : ℝ} (hε : 0 < ε) :=
    pauliNum_cbFamQ_eq Q hm hM₁ hM₂ hmγ hΛ hPV₁ hPV₂ hδ hp' hp hq.le 0 hε
  have hAsm {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : EFInt (U ε) ∧ EFInt (V ε) ∧ EFInt (W ε) :=
    efInt_asmH_cb Q hm hmγ hΛ hM₁.le hM₂.le hp' hp hp0' hp0 hq 0 0 hε hε1
  have hA {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : EFInt (A ε) := by
    obtain ⟨hU, hV, hW⟩ := hAsm hε hε1
    exact (((hU.const_mul b).add (hV.const_mul (b * a ε))).add (hW.const_mul c)).const_mul (-I * B)
  have hAe {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
      energyFirstIntegral (A ε) = -I * B *
        (b * energyFirstIntegral (U ε) + b * a ε * energyFirstIntegral (V ε) +
          c * energyFirstIntegral (W ε)) := by
    obtain ⟨hU, hV, hW⟩ := hAsm hε hε1
    simp only [A, efi_const_mul, efi_add ((hU.const_mul b).add (hV.const_mul (b * a ε)))
      (hW.const_mul c), efi_add (hU.const_mul b) (hV.const_mul (b * a ε))]
  have hGL {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
      EFInt (fun k => (b * chainC Q.e) * G ε k) := by
    have he : (fun k => A ε k + (-1) * cbPO (P ε) 0 p' p k) =
        fun k => (b * chainC Q.e) * G ε k := by
      funext k
      rw [hdec hε]
      ring
    exact he ▸ (hA hε hε1).add ((hfixed hε).2.const_mul (-1))
  have hLng : Tendsto (fun ε => (b * chainC Q.e) * energyFirstIntegral (G ε))
      (𝓝[>] 0) (𝓝 0) := by
    by_cases hbc : b * chainC Q.e = 0
    · simp [hbc]
    · have hG : ∀ᶠ ε in 𝓝[>] (0 : ℝ), EFInt (G ε) := by
        filter_upwards [ev_pos_le_one] with ε ⟨hε, hε1⟩
        have he : (fun k => (b * chainC Q.e)⁻¹ * ((b * chainC Q.e) * G ε k)) = G ε :=
          funext fun k => inv_mul_cancel_left₀ hbc _
        exact he ▸ (hGL hε hε1).const_mul _
      simpa only [mul_zero] using
        (tendsto_efi_cbLng0 Q hm hmγ hΛ hM₁.le hM₂.le hp' hp0' hq hG).const_mul (b * chainC Q.e)
  have hInt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      pauliNum Q.m p' p (cbFamQ Q 0 p' p ε) =
        -(energyFirstIntegral (A ε)) + (b * chainC Q.e) * energyFirstIntegral (G ε) := by
    filter_upwards [ev_pos_le_one] with ε ⟨hε, hε1⟩
    rw [(hfixed hε).1]
    change -energyFirstIntegral (cbPO (P ε) 0 p' p) = _
    rw [hdec hε, efi_sub (hA hε hε1) (hGL hε hε1), efi_const_mul (b * chainC Q.e) (G ε)]
    ring
  have hMain : Tendsto (fun ε => b * energyFirstIntegral (U ε) + c * energyFirstIntegral (W ε))
      (𝓝[>] 0) (𝓝 (b * ((I * cOne Q * (1 / 6) * logSum Q 0) *
        combVal Q.e Q.m s 1 (phMs Q) 0 - ∫ x in (0 : ℝ)..1, asmPhi Q (cbSpecX Q s 0) x))) :=
    tendsto_efi_asmH_main Q hm hmγ hΛ hM₁.le hM₂.le hp' hp hp0' hp0 hq hδ 0
  obtain ⟨L, hV⟩ : ∃ L : ℂ, Tendsto (fun ε => energyFirstIntegral (V ε)) (𝓝[>] 0) (𝓝 L) :=
    exists_tendsto_efi_asmH_dblU Q hm hmγ hΛ hM₁.le hM₂.le hp' hp hp0' hp0 hq 0 0
  have ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous a := by
      dsimp only [a]
      fun_prop
    simpa [a] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hVan : Tendsto (fun ε => (b * a ε) * energyFirstIntegral (V ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (ha.const_mul b).mul hV
  have hLim : Tendsto (fun ε => pauliNum Q.m p' p (cbFamQ Q 0 p' p ε))
      (𝓝[>] 0) (𝓝 (cbFixValX Q 0 s)) := by
    have h := (((hMain.add hVan).const_mul (-I * B)).neg.add hLng)
    simp only [add_zero] at h
    have hval : -(-I * B * (b * ((I * cOne Q * (1 / 6) * logSum Q 0) *
        combVal Q.e Q.m s 1 (phMs Q) 0 - ∫ x in (0 : ℝ)..1, asmPhi Q (cbSpecX Q s 0) x))) =
        cbFixValX Q 0 s := by
      unfold cbFixValX
      dsimp only [b, B]
      ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [hInt, ev_pos_le_one] with ε hI ⟨hε, hε1⟩
    rw [hI, hAe hε hε1]
    ring
  exact tendsto_nhds_unique
    (tendsto_pauliNum_cbFamQ Q hm hmγ hΛ h₁ h₂ hp' hp hq.le 0)
    hLim

end QED.ChainProof.CtLoB
