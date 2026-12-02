/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamRows
import QED.ChainProof.SetDWardParamMinors
import QED.ChainProof.SetDWardParamOnShellAlgebra
import QED.ChainProof.SetDWardParamWordGap
import QED.ChainProof.SetDWardParamRepeatGap

/-! # The uniform mass gap for all on-shell spacelike set (d) words -/

public section

open QED.Integration.LoopParam
open QED.ChainProof.SetDNest (sdSlots)

namespace QED.ChainProof.SetDWard

private theorem sd_paramOffsets_split (g : Fin 3) (p q : Fin 4 → ℝ) :
    sdParamOffsets g p q =
      fun i => (sdParamMeanCoeff i : ℝ) • (p + (1 / 2 : ℝ) • q) +
        (sdParamDiffCoeff g i : ℝ) • ((1 / 2 : ℝ) • q) := by
  funext i μ
  fin_cases g <;> fin_cases i <;>
    simp [sdParamOffsets, sdParamMeanCoeff, sdParamDiffCoeff, sdSlots,
      Fin.addCases, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem sd_paramWord_rest_gap (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ)
    (m M b : ℝ) (hm : 0 < m) (hb : 0 < b) (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2)
    (z : Fin 9 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1)
    (hU : symanzikU (sdParamAlpha o g) z ≠ 0) :
    min (m ^ 2) b / 8 ≤ (∑ i, z i * (sdParamMasses γ m M i) ^ 2) -
      m ^ 2 * remainder (sdParamAlpha o g) z (fun i => (sdParamMeanCoeff i : ℝ)) := by
  let r : Fin 4 → ℝ := ![m, 0, 0, 0]
  have hr : r 0 = m := rfl
  have hrsq : Minkowski.dot r r = -m ^ 2 := by
    simp [r, Minkowski.dot_eq, pow_two]
  have h0 : Minkowski.dot r 0 = 0 := by simp [Minkowski.dot_eq]
  have h0' : Minkowski.dot 0 0 = 0 := by simp [Minkowski.dot_eq]
  have h := sd_paramWord_gap_of_small_energy o g γ m M b m r 0 hm hb hγ hM
    (le_add_of_nonneg_right (by positivity)) hr rfl z hz hz1 hU
  have he : sdParamOffsets g r 0 =
      fun i => (sdParamMeanCoeff i : ℝ) • r + (sdParamDiffCoeff g i : ℝ) • 0 := by
    simp only [sd_paramOffsets_split, smul_zero, add_zero]
  rw [he, sd_symanzikV_split _ _ _ _ _ h0, hrsq, h0', zero_mul, add_zero] at h
  linarith only [h]

/-- At fixed positive photon masses, the gap bound holds on the entire nondegenerate
barycentric domain for any spacelike on-shell pair, including zero transfer. -/
theorem sd_paramWord_gap_onShell (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m M b : ℝ)
    (p' p : Fin 4 → ℝ) (hm : 0 < m) (hb : 0 < b) (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (z : Fin 9 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1)
    (hU : symanzikU (sdParamAlpha o g) z ≠ 0) :
    min (m ^ 2) b / 8 ≤
      symanzikV (sdParamAlpha o g) (sdParamOffsets g p (p' - p)) (sdParamMasses γ m M) z := by
  let r := (1 / 2 : ℝ) • (p' + p)
  let k := (1 / 2 : ℝ) • (p' - p)
  have he : p + k = r := by
    funext μ
    simp [r, k, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hk : 0 ≤ Minkowski.dot k k := by
    have e : Minkowski.dot k k = Minkowski.dot (p' - p) (p' - p) / 4 := by
      simp only [k, Minkowski.dot_eq, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    positivity
  have h0 : Minkowski.dot r k = 0 := sd_pair_average_dot_halfDiff m p' p hp' hp
  have hs : Minkowski.dot r r + Minkowski.dot k k = -m ^ 2 :=
    sd_pair_average_sq_add_halfDiff_sq m p' p hp' hp
  have hsplit : sdParamOffsets g p (p' - p) =
      fun i => (sdParamMeanCoeff i : ℝ) • r + (sdParamDiffCoeff g i : ℝ) • k := by
    rw [sd_paramOffsets_split]
    change (fun i => _ • (p + k) + _ • k) = _
    rw [he]
  rw [hsplit, sd_symanzikV_split _ _ _ _ _ h0]
  have hbase := sd_paramWord_rest_gap o g γ m M b hm hb hγ hM z hz hz1 hU
  have hR := sd_remainder_mean_le_diff o g z hz hU
  have hpos := mul_nonneg hk (sub_nonneg.mpr hR)
  have hdot : Minkowski.dot r r = -m ^ 2 - Minkowski.dot k k := by linarith
  rw [hdot]
  nlinarith only [hbase, hpos]

/-- A doubled propagator has the same mass gap after combining its two parameters. -/
theorem sd_paramRepeatedWord_gap_onShell (o : Bool) (g : Fin 3) (j : Fin 4)
    (γ : Fin 3 → ℝ) (m M b : ℝ) (p' p : Fin 4 → ℝ) (hm : 0 < m) (hb : 0 < b)
    (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (z : Fin 10 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1)
    (hU : symanzikU (sdParamRepeat (sdParamAlpha o g) j) z ≠ 0) :
    min (m ^ 2) b / 8 ≤ symanzikV (sdParamRepeat (sdParamAlpha o g) j)
      (sdParamRepeat (sdParamOffsets g p (p' - p)) j)
      (sdParamRepeat (sdParamMasses γ m M) j) z := by
  rw [sd_paramRepeat_U] at hU
  rw [sd_paramRepeat_V]
  exact sd_paramWord_gap_onShell o g γ m M b p' p hm hb hγ hM hp' hp hq _
    (sd_paramMergedWeights_nonneg _ _ hz) ((sd_paramMergedWeights_sum _ _).trans hz1) hU

end QED.ChainProof.SetDWard

end
