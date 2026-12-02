/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegDispCtLoBXV
public import QED.ChainProof.SetCRegDispCtLoBAsmI
public import QED.ChainProof.SetCRegDispCtLoBPow
public import QED.ChainProof.SetCLimCtCDNum
import QED.ChainProof.SetCRegDispCtLoBCU
import QED.TwoLoop.VPHalfAtLimitPauli
import Mathlib.Tactic.Ring

/-!
# The assembly limits for the mass part of set (c)
-/

public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace QED.ChainProof.CtLoB

open QED.WickModel (Params)
open QED.OneLoop (energyFirstIntegral)
open QED.TwoLoop.VPUnitNested
open QED.TwoLoop.VPHalfAtGen (powLimit specLimit)
open QED.TwoLoop.VPHalfAtLimit (continuous_pauliChain pauliChain_quadratic pauliChain_bound)
open QED.TwoLoop.VPHalfAtAssembly (cOne logSum specMu)
open QED.ChainProof.SetCPauli (mergeC)

private theorem hb_mass_lower (Q : Params) (hM₁ : Q.m ≤ Q.M₁) (hM₂ : Q.m ≤ Q.M₂)
    (f : Fin 3) : Q.m ≤ Q.mass f := by
  fin_cases f
  · exact le_rfl
  · exact hM₁
  · exact hM₂

private theorem hb_snoc_phMs (Q : Params) (μ : ℝ) :
    Fin.snoc (phMs Q) μ = specMs Q.mγ Q.Λ μ := by
  funext i
  fin_cases i <;> rfl

private theorem hb_specMs_lower (Q : Params) {M x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (i : Fin 5) :
    min (min Q.mγ Q.Λ) (2 * M) ≤ specMs Q.mγ Q.Λ (specMu M x) i := by
  have hγ : min (min Q.mγ Q.Λ) (2 * M) ≤ Q.mγ := (min_le_left _ _).trans (min_le_left _ _)
  have hΛ : min (min Q.mγ Q.Λ) (2 * M) ≤ Q.Λ := (min_le_left _ _).trans (min_le_right _ _)
  have hμ : min (min Q.mγ Q.Λ) (2 * M) ≤ specMu M x :=
    (min_le_right _ _).trans (two_mul_le_specMu_hB hx)
  fin_cases i <;> first | exact hγ | exact hΛ | exact hμ

section AsmL
variable (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) (hM₁ : Q.m ≤ Q.M₁)
  (hM₂ : Q.m ≤ Q.M₂) {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -Q.m ^ 2)
  (hp : Minkowski.dot p p = -Q.m ^ 2) (hp0' : 0 < p' 0) (hp0 : 0 < p 0)
  (hq : 0 < Minkowski.dot (p' - p) (p' - p))
include hm hmγ hΛ hM₁ hM₂ hp' hp hp0' hp0

/-- Assembly bounds and the limits of the power and spectral pieces for an undoubled vertex. -/
private theorem hb_asm_und {N : (Fin 4 → ℝ) → ℂ} {α : ℂ} {CN : ℝ}
    (hNc : Continuous N) (hNq : ∀ v : Fin 3 → ℝ, ∃ β γ : ℂ, ∀ t : ℝ,
      N (Fin.cons t v : Fin 4 → ℝ) = α * (t : ℂ) ^ 2 + β * t + γ)
    (hNb : ∀ ℓ, ‖N ℓ‖ ≤ CN * (1 + ‖ℓ‖) ^ 2) :
    (∃ C : ℝ, 0 ≤ C ∧ AsmGood Q (undV N Q.m (phMs Q) p' p) C) ∧
      Tendsto (fun ε => energyFirstIntegral (asmPow (undV N Q.m (phMs Q) p' p) 1 ε))
        (𝓝[>] 0) (𝓝 (powLimit α N Q.m p' p 1 (phMs Q))) ∧
      ∀ f, ∀ x ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun ε => energyFirstIntegral (asmSpec (undV N Q.m (phMs Q) p' p) 2
          (Q.mass f) x ε)) (𝓝[>] 0)
          (𝓝 (specLimit α N Q.m p' p 2 1 (phMs Q) ![Q.mass f] ![x])) := by
  let M₀ := min (min Q.mγ Q.Λ) Q.m
  have hM₀ : 0 < M₀ := lt_min (lt_min hmγ hΛ) hm
  have hMs (i : Fin 4) : M₀ ≤ phMs Q i := (min_le_left _ _).trans (le_phMs Q i)
  have hf := hb_mass_lower Q hM₁ hM₂
  exact ⟨asmGood_undV hm hM₀ hp' hp hp0' hp0 hNc hNq hNb (by norm_num) (phMs Q) hMs Q
      (min_le_right _ _) hf,
    tendsto_undV_pow hm hM₀ hp' hp hp0' hp0 hNc hNq hNb 1 (by norm_num) (phMs Q) hMs,
    fun f x hx => tendsto_undV_spec hm hM₀ hp' hp hp0' hp0 hNc hNq hNb 2 le_rfl (phMs Q) hMs
        ((min_le_right _ _).trans (hf f)) hx⟩

/-- Assembly bounds and the corresponding limits with one doubled line. -/
private theorem hb_asm_dbl {N : (Fin 4 → ℝ) → ℂ} {α : ℂ} {CN : ℝ}
    (hNc : Continuous N) (hNq : ∀ v : Fin 3 → ℝ, ∃ β γ : ℂ, ∀ t : ℝ,
      N (Fin.cons t v : Fin 4 → ℝ) = α * (t : ℂ) ^ 2 + β * t + γ)
    (hNb : ∀ ℓ, ‖N ℓ‖ ≤ CN * (1 + ‖ℓ‖) ^ 2) (d : Fin 2) :
    (∃ C : ℝ, 0 ≤ C ∧ AsmGood Q (dblV N Q.m (phMs Q) d p' p) C) ∧
      Tendsto (fun ε => energyFirstIntegral (asmPow (dblV N Q.m (phMs Q) d p' p) 1 ε))
        (𝓝[>] 0) (𝓝 (dblPowLimit α N Q.m d p' p 1 (phMs Q))) ∧
      ∀ f, ∀ x ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun ε => energyFirstIntegral (asmSpec (dblV N Q.m (phMs Q) d p' p) 2
          (Q.mass f) x ε)) (𝓝[>] 0)
          (𝓝 (dblSpecLimit α N Q.m d p' p 2 1 (phMs Q) ![Q.mass f] ![x])) := by
  let M₀ := min (min Q.mγ Q.Λ) Q.m
  have hM₀ : 0 < M₀ := lt_min (lt_min hmγ hΛ) hm
  have hMs (i : Fin 4) : M₀ ≤ phMs Q i := (min_le_left _ _).trans (le_phMs Q i)
  have hf := hb_mass_lower Q hM₁ hM₂
  exact ⟨asmGood_dblV hm hM₀ hp' hp hp0' hp0 hNc hNq hNb d (by norm_num) (phMs Q) hMs Q
      (min_le_right _ _) hf,
    tendsto_dblV_pow hm hM₀ hp' hp hp0' hp0 hNc hNq hNb d 1 (by norm_num) (phMs Q) hMs,
    fun f x hx => tendsto_dblV_spec hm hM₀ hp' hp hp0' hp0 hNc hNq hNb d 2 le_rfl (phMs Q) hMs
        ((min_le_right _ _).trans (hf f)) hx⟩

include hq in
theorem tendsto_efi_asmH_main (hδ : Q.δ₂ = 0) (d : Fin 2) :
    Tendsto (fun ε =>
        -((Q.δm * Q.m : ℝ) : ℂ) * QED.OneLoop.energyFirstIntegral
            (asmH Q (undV (undChain Q.e Q.m d p' p) Q.m (phMs Q) p' p) ε) +
          mergeC Q.m Q.δ₂ Q.δm * QED.OneLoop.energyFirstIntegral
            (asmH Q (dblV (pauliChain Q.e Q.m p' p) Q.m (phMs Q) d p' p) ε))
      (𝓝[>] 0)
      (𝓝 (-((Q.δm * Q.m : ℝ) : ℂ) *
        ((I * cOne Q * (1 / 6) * logSum Q 0) *
            combVal Q.e Q.m (Minkowski.dot (p' - p) (p' - p)) 1 (phMs Q) d -
          ∫ x in (0 : ℝ)..1, asmPhi Q (cbSpecX Q (Minkowski.dot (p' - p) (p' - p)) d) x))) := by
  obtain ⟨hUc, hUq, hUb⟩ := undChain_engine Q.e Q.m d p' p
  obtain ⟨α, hPq⟩ := pauliChain_quadratic Q.e Q.m p' p
  obtain ⟨_, hPb⟩ := pauliChain_bound Q.e Q.m p' p
  have hPc := continuous_pauliChain Q.e Q.m p' p
  obtain ⟨⟨_, hCU, hAU⟩, hUL, hUS⟩ :=
    hb_asm_und Q hm hmγ hΛ hM₁ hM₂ hp' hp hp0' hp0 hUc hUq hUb
  obtain ⟨⟨_, hCP, hAP⟩, hPL, hPS⟩ :=
    hb_asm_dbl Q hm hmγ hΛ hM₁ hM₂ hp' hp hp0' hp0 hPc hPq hPb d
  have hUM ε := measurable_undV hUc Q.m (phMs Q) p' p ε
  have hPM ε := measurable_dblV hPc Q.m (phMs Q) d p' p ε
  have hmass (f : Fin 3) := hm.trans_le (hb_mass_lower Q hM₁ hM₂ f)
  have hmass_ne (f : Fin 3) : Q.mass f ≠ 0 := (hmass f).ne'
  let U (M x : ℝ) := specLimit 0 (undChain Q.e Q.m d p' p) Q.m p' p 2 1 (phMs Q) ![M] ![x]
  let P (M x : ℝ) := dblSpecLimit α (pauliChain Q.e Q.m p' p) Q.m d p' p 2 1 (phMs Q) ![M] ![x]
  have hUi := intervalIntegrable_asmPhi Q hUM hCU hAU (S := U) hUS
  have hPi := intervalIntegrable_asmPhi Q hPM hCP hAP (S := P) hPS
  have hU := tendsto_efi_asmH Q hmass_ne hUM hCU hAU hUL (S := U) hUS
  have hP := tendsto_efi_asmH Q hmass_ne hPM hCP hAP hPL (S := P) hPS
  rw [powLimit_undChain_eq hm hp' hp hp0' hp0 hq 1 (phMs Q) (by norm_num)
    (phMs_pos Q hmγ hΛ) d] at hU
  rw [dblPowLimit_pauliChain_eq hm hp' hp hp0' hp0 hq hPq 1 (phMs Q) (by norm_num)
    (phMs_pos Q hmγ hΛ) d] at hP
  let s := Minkowski.dot (p' - p) (p' - p)
  let a := I * cOne Q * (1 / 6) * logSum Q 0
  let b := -((Q.δm * Q.m : ℝ) : ℂ)
  have hc : mergeC Q.m Q.δ₂ Q.δm = b * (-(2 * (Q.m : ℂ))) := by
    rw [mergeC, hδ]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, b]
    ring
  have hV := (hU.const_mul b).add (hP.const_mul (mergeC Q.m Q.δ₂ Q.δm))
  convert hV using 1
  apply congrArg nhds
  have hJ := undValJ_sub_dblValJ (e := Q.e) hm (lt_min hmγ hΛ) p' p hq.le
      (by norm_num : 1 ≤ 2 + 2) (le_phMs Q) d
  have hI :
      (∫ x in (0 : ℝ)..1, asmPhi Q U x) - 2 * (Q.m : ℂ) *
        (∫ x in (0 : ℝ)..1, asmPhi Q P x) =
      ∫ x in (0 : ℝ)..1, asmPhi Q (cbSpecX Q s d) x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hUi (hPi.const_mul _)]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
    dsimp only [asmPhi]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    let Ms := specMs Q.mγ Q.Λ (specMu (Q.mass f) x)
    have hM₀ : 0 < min (min Q.mγ Q.Λ) (2 * Q.mass f) :=
      lt_min (lt_min hmγ hΛ) (mul_pos (by norm_num) (hmass f))
    have hMs : ∀ i, min (min Q.mγ Q.Λ) (2 * Q.mass f) ≤ Ms i :=
      hb_specMs_lower Q hx
    have hMs_pos i := hM₀.trans_le (hMs i)
    have hUx : U (Q.mass f) x = ((x * (1 - x) : ℝ) : ℂ)⁻¹ *
        undValJ Q.e Q.m p' p 2 Ms := by
      change ((x * (1 - x) : ℝ) : ℂ)⁻¹ *
        powLimit 0 (undChain Q.e Q.m d p' p) Q.m p' p 2
          (Fin.snoc (phMs Q) (specMu (Q.mass f) x)) = _
      rw [hb_snoc_phMs, powLimit_undChain_eq hm hp' hp hp0' hp0 hq 2 Ms
        (by norm_num) hMs_pos d]
    have hPx : P (Q.mass f) x = ((x * (1 - x) : ℝ) : ℂ)⁻¹ *
        dblValJ Q.e Q.m p' p 2 Ms d := by
      change ((x * (1 - x) : ℝ) : ℂ)⁻¹ *
        dblPowLimit α (pauliChain Q.e Q.m p' p) Q.m d p' p 2
          (Fin.snoc (phMs Q) (specMu (Q.mass f) x)) = _
      rw [hb_snoc_phMs, dblPowLimit_pauliChain_eq hm hp' hp hp0' hp0 hq hPq 2 Ms
        (by norm_num) hMs_pos d]
    rw [hUx, hPx, cbSpecX, ← undValJ_sub_dblValJ (e := Q.e) hm hM₀ p' p hq.le
      (by norm_num : 2 ≤ 3 + 2) hMs d]
    ring
  change b * (a * _ - _) =
    b * (a * _ - _) + mergeC Q.m Q.δ₂ Q.δm * (a * _ - _)
  rw [hc, ← hJ, ← hI]
  ring

theorem exists_tendsto_efi_asmH_dblU (_hq : 0 < Minkowski.dot (p' - p) (p' - p))
    (d d' : Fin 2) : ∃ L : ℂ,
    Tendsto (fun ε => QED.OneLoop.energyFirstIntegral
      (asmH Q (dblV (undChain Q.e Q.m d' p' p) Q.m (phMs Q) d p' p) ε)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨hNc, hNq, hNb⟩ := undChain_engine Q.e Q.m d' p' p
  obtain ⟨⟨_, hC, hA⟩, hL, hS⟩ :=
    hb_asm_dbl Q hm hmγ hΛ hM₁ hM₂ hp' hp hp0' hp0 hNc hNq hNb d
  have hmass (f : Fin 3) := (hm.trans_le (hb_mass_lower Q hM₁ hM₂ f)).ne'
  let S (M x : ℝ) :=
    dblSpecLimit 0 (undChain Q.e Q.m d' p' p) Q.m d p' p 2 1 (phMs Q) ![M] ![x]
  exact ⟨_, tendsto_efi_asmH Q hmass (measurable_dblV hNc Q.m (phMs Q) d p' p) hC hA hL
    (S := S) hS⟩

theorem efInt_asmH_cb (_hq : 0 < Minkowski.dot (p' - p) (p' - p))
    (d d' : Fin 2) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    EFInt (asmH Q (undV (undChain Q.e Q.m d' p' p) Q.m (phMs Q) p' p) ε) ∧
    EFInt (asmH Q (dblV (undChain Q.e Q.m d' p' p) Q.m (phMs Q) d p' p) ε) ∧
    EFInt (asmH Q (dblV (pauliChain Q.e Q.m p' p) Q.m (phMs Q) d p' p) ε) := by
  obtain ⟨hUc, hUq, hUb⟩ := undChain_engine Q.e Q.m d' p' p
  obtain ⟨α, hPq⟩ := pauliChain_quadratic Q.e Q.m p' p
  obtain ⟨_, hPb⟩ := pauliChain_bound Q.e Q.m p' p
  have hPc := continuous_pauliChain Q.e Q.m p' p
  obtain ⟨⟨_, hCU, hAU⟩, -, -⟩ :=
    hb_asm_und Q hm hmγ hΛ hM₁ hM₂ hp' hp hp0' hp0 hUc hUq hUb
  obtain ⟨⟨_, hCD, hAD⟩, -, -⟩ :=
    hb_asm_dbl Q hm hmγ hΛ hM₁ hM₂ hp' hp hp0' hp0 hUc hUq hUb d
  obtain ⟨⟨_, hCP, hAP⟩, -, -⟩ :=
    hb_asm_dbl Q hm hmγ hΛ hM₁ hM₂ hp' hp hp0' hp0 hPc hPq hPb d
  exact ⟨efInt_asmH Q (measurable_undV hUc Q.m (phMs Q) p' p) hCU hAU hε hε1,
    efInt_asmH Q (measurable_dblV hUc Q.m (phMs Q) d p' p) hCD hAD hε hε1,
    efInt_asmH Q (measurable_dblV hPc Q.m (phMs Q) d p' p) hCP hAP hε hε1⟩

end AsmL

end QED.ChainProof.CtLoB
