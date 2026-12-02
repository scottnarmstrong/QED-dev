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
import QED.ChainProof.SetCRegDispCtLoBDec
import Mathlib.Tactic.Ring

/-!
# The outgoing-line mass part at fixed momentum transfer
-/

public section

open Complex MeasureTheory Filter Topology
open scoped Real

namespace QED.ChainProof.CtLoB

open QED.WickModel (Params)
open QED.OneLoop (energyFirstIntegral)
open QED.TwoLoop.PauliZero (restMomentum dot_restMomentum restMomentum_pos)
open QED.TwoLoop.PauliZeroLimit (pauliNum)
open QED.TwoLoop.VPUnitNested
open QED.TwoLoop.VPHalfAtAssembly (cOne logSum efi_sub ev_pos_le_one)
open QED.ChainProof.SetCPauli (mergeC)


/-- The outgoing-line Pauli numerator at fixed momentum after removal of the prescription. -/
theorem pauliNum_cbLimQ_out (Q : Params) (hδ : Q.δ₂ = 0) (hm : 0 < Q.m) (hM₁ : Q.m < Q.M₁)
    (hM₂ : Q.m < Q.M₂) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) (hPV₁ : 1 + Q.c₁ + Q.c₂ = 0)
    (hPV₂ : Q.m ^ 2 + Q.c₁ * Q.M₁ ^ 2 + Q.c₂ * Q.M₂ ^ 2 = 0) {p : Fin 4 → ℝ}
    (hp : Minkowski.dot p p = -Q.m ^ 2) (hp0 : 0 < p 0)
    (hq : 0 < Minkowski.dot (restMomentum Q.m - p) (restMomentum Q.m - p)) :
    pauliNum Q.m (restMomentum Q.m) p (cbLimQ Q 1 (restMomentum Q.m) p) =
      cbFixValX Q 1 (Minkowski.dot (restMomentum Q.m - p) (restMomentum Q.m - p)) := by

  let r := restMomentum Q.m
  let s := Minkowski.dot (r - p) (r - p)
  let B : ℂ := (((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ)
  let b : ℂ := -((Q.δm * Q.m : ℝ) : ℂ)
  let c := mergeC Q.m Q.δ₂ Q.δm
  let w := b * chainC Q.e
  let U := asmH Q (undV (undChain Q.e Q.m 1 r p) Q.m (phMs Q) r p)
  let D := asmH Q (dblV (undChain Q.e Q.m 1 r p) Q.m (phMs Q) 1 r p)
  let V := asmH Q (dblV (pauliChain Q.e Q.m r p) Q.m (phMs Q) 1 r p)
  let L := cbLng1 Q r p
  let A (ε : ℝ) (k : Fin 4 → ℝ) :=
    -I * B * (b * U ε k + b * ((ε : ℂ) * I) * D ε k + c * V ε k)
  have hr : Minkowski.dot r r = -Q.m ^ 2 := dot_restMomentum
  have hr0 : 0 < r 0 := restMomentum_pos hm
  have hFam := tendsto_pauliNum_cbFamQ Q hm hmγ hΛ (pow_le_pow_left₀ hm.le hM₁.le 2)
    (pow_le_pow_left₀ hm.le hM₂.le 2) hr hp hq.le 1
  have hStep (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
      pauliNum Q.m r p (cbFamQ Q 1 r p ε) =
          -energyFirstIntegral (cbPO { Q with ε := ε } 1 r p) ∧
        cbPO { Q with ε := ε } 1 r p = (fun k => A ε k - w * L ε k) ∧
        EFInt (cbPO { Q with ε := ε } 1 r p) ∧
        EFInt (U ε) ∧ EFInt (D ε) ∧ EFInt (V ε) := by
    obtain ⟨he, hPO⟩ :=
      pauliNum_cbFamQ_eq Q hm hM₁ hM₂ hmγ hΛ hPV₁ hPV₂ hδ hr hp hq.le 1 hε
    have hdec : cbPO { Q with ε := ε } 1 r p = (fun k => A ε k - w * L ε k) := by
      funext k
      exact cbPO_one_dec (P := { Q with ε := ε }) hε hδ hm.ne' hr hp hq k
    exact ⟨he, hdec, hPO,
      efInt_asmH_cb Q hm hmγ hΛ hM₁.le hM₂.le hr hp hr0 hp0 hq 1 1 hε hε1⟩
  have hAint {ε : ℝ} (hU : EFInt (U ε)) (hD : EFInt (D ε)) (hV : EFInt (V ε)) :
      EFInt (A ε) :=
    ((((hU.const_mul b).add (hD.const_mul (b * ((ε : ℂ) * I)))).add
      (hV.const_mul c)).const_mul (-I * B))
  have hWeighted (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : EFInt (fun k => w * L ε k) := by
    obtain ⟨-, hdec, hPO, hU, hD, hV⟩ := hStep ε hε hε1
    have hDiff := (hAint hU hD hV).add (hPO.const_mul (-1))
    have hEq : (fun k => A ε k + (-1) * cbPO { Q with ε := ε } 1 r p k) =
        (fun k => w * L ε k) := by
      rw [hdec]
      funext k
      ring
    exact hEq ▸ hDiff
  have hW : Tendsto (fun ε => w * energyFirstIntegral (L ε)) (𝓝[>] 0) (𝓝 0) := by
    by_cases hw : w = 0
    · simp only [hw, zero_mul]
      exact tendsto_const_nhds
    · have hL : ∀ᶠ ε in 𝓝[>] (0 : ℝ), EFInt (L ε) := by
        filter_upwards [ev_pos_le_one] with ε ⟨hε, hε1⟩
        have hI := (hWeighted ε hε hε1).const_mul w⁻¹
        simpa only [← mul_assoc, inv_mul_cancel₀ hw, one_mul] using hI
      simpa only [mul_zero] using
        (tendsto_efi_cbLng1 Q hm hmγ hΛ hM₁.le hM₂.le hp hp0 hq hL).const_mul w
  have h0 : Tendsto (fun ε : ℝ => b * ((ε : ℂ) * I)) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, mul_zero] using (he.mul_const I).const_mul b
  obtain ⟨lD, hDl⟩ := exists_tendsto_efi_asmH_dblU Q hm hmγ hΛ hM₁.le hM₂.le hr hp hr0 hp0 hq 1 1
  have hMain := tendsto_efi_asmH_main Q hm hmγ hΛ hM₁.le hM₂.le hr hp hr0 hp0 hq hδ 1
  have hSum := ((hMain.add (h0.mul hDl)).const_mul (I * B)).add hW
  rw [zero_mul, add_zero, add_zero] at hSum
  have hFinal : Tendsto (fun ε => pauliNum Q.m r p (cbFamQ Q 1 r p ε)) (𝓝[>] 0)
      (𝓝 (cbFixValX Q 1 s)) := by
    have hMatch : I * B * (b * ((I * cOne Q * (1 / 6) * logSum Q 0) *
        combVal Q.e Q.m s 1 (phMs Q) 1 - ∫ x in (0 : ℝ)..1, asmPhi Q (cbSpecX Q s 1) x)) =
        cbFixValX Q 1 s := by
      unfold cbFixValX
      dsimp only [B, b]
      ring
    change Tendsto _ _ (𝓝 (I * B * (b * ((I * cOne Q * (1 / 6) * logSum Q 0) *
      combVal Q.e Q.m s 1 (phMs Q) 1 - ∫ x in (0 : ℝ)..1, asmPhi Q (cbSpecX Q s 1) x)))) at hSum
    rw [hMatch] at hSum
    refine hSum.congr' ?_
    filter_upwards [ev_pos_le_one] with ε ⟨hε, hε1⟩
    obtain ⟨he, hdec, -, hU, hD, hV⟩ := hStep ε hε hε1
    rw [he, hdec, efi_sub (hAint hU hD hV) (hWeighted ε hε hε1), efi_const_mul]
    rw [efi_const_mul,
      efi_add ((hU.const_mul b).add (hD.const_mul (b * ((ε : ℂ) * I)))) (hV.const_mul c),
      efi_add (hU.const_mul b) (hD.const_mul (b * ((ε : ℂ) * I)))]
    simp only [efi_const_mul, U, D, V, c, r]
    ring
  exact tendsto_nhds_unique hFam hFinal

end QED.ChainProof.CtLoB
