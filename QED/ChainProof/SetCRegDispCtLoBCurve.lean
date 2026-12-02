/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegDispCtLoBXV
public import QED.ChainProof.SetCRegDispCtLoBCD
public import QED.ChainProof.SetCRegDispCtLoBZeroJ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The zero-transfer limit of the fixed-momentum mass part
-/

public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace QED.ChainProof.CtLoB

open QED.WickModel (Params)
open QED.TwoLoop.VPHalfAtAssembly (cOne logSum)
open QED.TwoLoop.PauliZeroLimit (curveQ curveQ_neg evenQuot)
open QED.OneLoop.VertexLimit (kappa)
open QED.Integration (feynmanMeasure)
/-- The factor left by dividing the Pauli numerator by the square of the curve parameter. -/
private theorem tendsto_hb_curve_factor (m : ℝ) :
    Tendsto (fun u => ((curveQ m u / u ^ 2 : ℝ) : ℂ) * (4 * (m : ℂ) ^ 2 + curveQ m u) ^ 2)
      (𝓝[≠] 0) (𝓝 (64 * (m : ℂ) ^ 6)) := by
  have hq : Tendsto (curveQ m) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_curveQ_nhdsGE m).mono_right nhdsWithin_le_nhds
  have h₁ := (Complex.continuous_ofReal.tendsto _).comp (tendsto_curveQ_div m)
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp hq
  have h := h₁.mul ((tendsto_const_nhds (x := 4 * (m : ℂ) ^ 2)).add h₂ |>.pow 2)
  convert h using 1
  · rfl
  · apply congrArg nhds
    push_cast
    ring

/-- Continuity of the Feynman-parameter integral of the combined mass kernel at zero transfer. -/
private theorem tendsto_hb_fixed_integral (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ)
    (hΛ : 0 < Q.Λ) (d : Fin 2) :
    Tendsto (fun s => ∫ z, (undKernJ Q.m s 1 (phMs Q) z -
        2 * Q.m ^ 2 * dblKernJ Q.m s 1 (phMs Q) d z) ∂feynmanMeasure)
      (𝓝[≥] 0)
      (𝓝 (∫ z, (undKernJ Q.m 0 1 (phMs Q) z -
        2 * Q.m ^ 2 * dblKernJ Q.m 0 1 (phMs Q) d z) ∂feynmanMeasure)) := by
  have hspl (s : ℝ) (hs : 0 ≤ s) :
      ∫ z, (undKernJ Q.m s 1 (phMs Q) z - 2 * Q.m ^ 2 * dblKernJ Q.m s 1 (phMs Q) d z)
        ∂feynmanMeasure =
      (∫ z, undKernJ Q.m s 1 (phMs Q) z ∂feynmanMeasure) -
        2 * Q.m ^ 2 * ∫ z, dblKernJ Q.m s 1 (phMs Q) d z ∂feynmanMeasure := by
    rw [← integral_const_mul, ← integral_sub
      (integrable_undKernJ hm hs (lt_min hmγ hΛ) (by norm_num) (le_phMs Q))
      ((integrable_dblKernJ hm hs (lt_min hmγ hΛ) (by norm_num) (le_phMs Q) d).const_mul _)]
  rw [hspl 0 le_rfl]
  refine Tendsto.congr' ?_ ((tendsto_integral_undKernJ hm (lt_min hmγ hΛ) (j := 1)
    (by norm_num) (le_phMs Q)).sub
    ((tendsto_integral_dblKernJ hm (lt_min hmγ hΛ) (j := 1)
      (by norm_num) (le_phMs Q) d).const_mul (2 * Q.m ^ 2)))
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
  exact (hspl s hs).symm

/-- Continuity of the combined fixed-momentum terms after extracting the Pauli numerator. -/
theorem tendsto_evenQuot_cbFixValV (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ)
    (hΛ : 0 < Q.Λ) (hM₁ : Q.m ≤ Q.M₁) (hM₂ : Q.m ≤ Q.M₂) (d : Fin 2) (S : ℝ → ℂ)
    (hS : ∀ u ∈ Ioo (-1 : ℝ) 1, u ≠ 0 → S u = cbFixValV Q d (curveQ Q.m u)) :
    Tendsto (evenQuot S) (𝓝[≠] 0) (𝓝 (cbZeroVal Q d)) := by
  have hmass (f : Fin 3) : 0 < Q.mass f := by
    fin_cases f
    · exact hm
    · exact hm.trans_le hM₁
    · exact hm.trans_le hM₂
  let B : ℂ := (((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ)
  let A : ℂ := I * cOne Q * (1 / 6) * logSum Q 0
  let J (s : ℝ) : ℂ :=
    ((∫ z, (undKernJ Q.m s 1 (phMs Q) z - 2 * Q.m ^ 2 * dblKernJ Q.m s 1 (phMs Q) d z)
      ∂feynmanMeasure : ℝ) : ℂ)
  let W (s : ℝ) : ℂ := ∑ f : Fin 3, (Q.loopCoeff f : ℂ) *
    (specFlavourW Q.m (Q.mass f) Q.mγ Q.Λ s d : ℂ)
  let D : ℂ := I * (-((Q.δm * Q.m : ℝ) : ℂ)) * (I * ((π ^ 2 / 6 : ℝ) : ℂ) * (4 * kappa Q.e))
  let g (u : ℝ) : ℂ := D *
    (((curveQ Q.m u / u ^ 2 : ℝ) : ℂ) * (4 * (Q.m : ℂ) ^ 2 + curveQ Q.m u) ^ 2) *
    (B * A * J (curveQ Q.m u) + 3 * (I * cOne Q) * W (curveQ Q.m u))
  have hJ : Tendsto J (𝓝[≥] 0) (𝓝 (J 0)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_hb_fixed_integral Q hm hmγ hΛ d)
  have hW : Tendsto W (𝓝[≥] 0) (𝓝 (W 0)) :=
    tendsto_finsetSum _ fun f _ => ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_specFlavourW_zero hm (hmass f) hmγ hΛ d)).const_mul _
  have hQ := tendsto_curveQ_nhdsGE Q.m
  have hg : Tendsto g (𝓝[≠] 0) (𝓝 (cbZeroVal Q d)) := by
    have h := ((tendsto_hb_curve_factor Q.m).const_mul D).mul
      (((hJ.comp hQ).const_mul (B * A)).add ((hW.comp hQ).const_mul (3 * (I * cOne Q))))
    convert h using 1
    · rfl
    · apply congrArg nhds
      unfold cbZeroVal
      dsimp only [D, B, A, J, W]
      ring
  refine hg.congr' ?_
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ Ioo (-1 : ℝ) 1 :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hev, self_mem_nhdsWithin] with u hu (hu0 : u ≠ 0)
  have hu' : -u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [evenQuot, hS u hu hu0, hS (-u) hu' (neg_ne_zero.2 hu0), curveQ_neg]
  simp only [g, cbFixValV, D, B, A, J, W]
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0
  push_cast
  field_simp [huc]
  ring

end QED.ChainProof.CtLoB
