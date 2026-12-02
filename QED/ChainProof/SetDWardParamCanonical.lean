/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamWordLimit
public import QED.TwoLoop.PauliZero
import QED.ChainProof.SetDWardParamContinuous
import QED.ChainProof.SetDWardParamSoftGap
import QED.ChainProof.SetDWardParamRepeatGap
import QED.ChainProof.SetDWardParamWordBounds

/-! # Continuity of each derivative word along the canonical pair -/

public section

open Complex MvPolynomial Filter
open scoped Topology
open QED.ChainProof.SetDNest
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint_mem_stdSimplex)
open QED.TwoLoop.PauliZero

namespace QED.ChainProof.SetDWard

private theorem sd_canonical_offsets_continuous (g : Fin 3) (m : ℝ) :
  Continuous (fun Q => sdParamOffsets g (restMomentum m) (boostMomentum m Q - restMomentum m)) := by
  have hboost : Continuous (boostMomentum m) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [boostMomentum] <;> fun_prop
  have hq : Continuous (fun Q => boostMomentum m Q - restMomentum m) :=
    hboost.sub continuous_const
  refine continuous_pi fun i => ?_
  change Fin (5 + 4) at i
  induction i using Fin.addCases with
  | left i =>
    simp only [sdParamOffsets, Fin.addCases_left]
    fin_cases i <;> simp [hboost] <;> fun_prop
  | right i =>
    cases h : (sdSlots g i).2 <;>
      simp only [sdParamOffsets, Fin.addCases_right, h, Bool.false_eq_true, ↓reduceIte] <;>
      first | exact continuous_const | exact hq

private theorem sd_canonical_repeat_continuous (g : Fin 3) (m : ℝ) (j : Fin 4) :
    Continuous (fun Q => sdParamRepeat
      (sdParamOffsets g (restMomentum m) (boostMomentum m Q - restMomentum m)) j) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases <;> simp only [sdParamRepeat, Fin.snoc_last, Fin.snoc_castSucc]
  all_goals exact (continuous_apply _).comp (sd_canonical_offsets_continuous g m)

private theorem sd_canonical_repeated_alpha (o : Bool) (g : Fin 3) (j : Fin 4) :
    (fun (i : Fin 10) (s : Fin 3) => (sdParamRepeat (sdParamRows o g) j i s : ℝ)) =
      sdParamRepeat (sdParamAlpha o g) j := by
  funext i s
  induction i using Fin.lastCases <;>
    simp only [sdParamRepeat, sdParamAlpha, Fin.snoc_castSucc, Fin.snoc_last]

/-- Every scalar differentiated value varies continuously through the canonical soft point,
including the terms with a doubled propagator. -/
theorem sd_continuousAt_canonical_word (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ)
    (m M b : ℝ) (v : Fin 4 → ℝ) (masked bump : Bool) (j : Fin 4)
    (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ)
    (hm : 0 < m) (hb : 0 < b) (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2) :
    ContinuousAt (fun Q : ℝ => sdParamWordValue o g γ m M (restMomentum m)
      (boostMomentum m Q - restMomentum m) v masked (some bump) j rs K) 0 := by
  let p (Q : ℝ) := sdParamOffsets g (restMomentum m) (boostMomentum m Q - restMomentum m)
  have hc : 0 < min (m ^ 2) b / 16 := by positivity
  have hgap := sd_paramWord_gap_eventually_canonical o g γ m M b hm hb hγ hM
  cases bump
  · have hh := sd_continuousAt_factorized_pvL (n := 8) (sdParamRows o g)
      (sdWardRows o) (sdParamClass g) (sd_paramRows_class o g)
      p (sd_canonical_offsets_continuous g m).continuousAt (sdParamMasses γ m M)
      (sdParamWordPoly m M v masked g (some false) j rs) K
      (sdParamWordDegree masked g (some false) j)
      (sd_paramWordPoly_degree m M v masked g (some false) j rs)
      (sd_paramWordDegree_le_two masked g (some false) j)
      (sd_paramBasis_wordNumerator o masked g j) (sd_paramAlpha_span o g) hc (by
        filter_upwards [hgap] with Q hQ x hx hU
        exact hQ _ (simplexPoint_mem_stdSimplex hx).1 (simplexPoint_mem_stdSimplex hx).2 hU)
    simp only [sdParamWordValue, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
    exact hh
  · let S (Q : ℝ) := sdParamRepeat (p Q) j
    let B := sdParamRepeat (sdParamMasses γ m M) j
    let P := sdParamWordPoly m M v masked g (some true) j rs
    let d := sdParamWordDegree masked g (some true) j
    let R : Fin 10 → MvPolynomial (Fin 4) ℂ := Fin.snoc P 1
    let d' : Fin 10 → ℕ := Fin.snoc d 0
    have hd (i : Fin 10) : (R i).totalDegree ≤ d' i := by
      induction i using Fin.lastCases with
      | last => simp only [R, d', Fin.snoc_last, totalDegree_one, le_refl]
      | cast i =>
        simp only [R, d', Fin.snoc_castSucc, P, d]
        exact sd_paramWordPoly_degree _ _ _ _ _ _ _ _ _
    have hd₂ (i : Fin 10) : d' i ≤ 2 := by
      induction i using Fin.lastCases with
      | last => simp only [d', Fin.snoc_last, Nat.zero_le]
      | cast i =>
        simp only [d', Fin.snoc_castSucc, d]
        exact sd_paramWordDegree_le_two _ _ _ _ _
    have hspan : ∀ y : Fin 3 → ℝ,
        (∀ i, ∑ s, (sdParamRepeat (sdParamRows o g) j i s : ℝ) * y s = 0) → y = 0 := by
      intro y hy
      apply sd_paramAlpha_span o g y
      intro i
      simpa only [sdParamRepeat, sdParamAlpha, Fin.snoc_castSucc] using hy i.castSucc
    have hh := sd_continuousAt_factorized_pvL (n := 9)
      (sdParamRepeat (sdParamRows o g) j) (sdWardRows o) (sdParamRepeat (sdParamClass g) j)
      (sd_paramRepeatedRows_class o g j) S (sd_canonical_repeat_continuous g m j).continuousAt
      B R K d' hd hd₂ (sd_paramBasis_wordDenominator o masked g j) hspan hc (by
        filter_upwards [hgap] with Q hQ x hx hU
        change symanzikU (fun i s => (sdParamRepeat (sdParamRows o g) j i s : ℝ)) _ ≠ 0 at hU
        rw [sd_canonical_repeated_alpha, sd_paramRepeat_U] at hU
        rw [sd_canonical_repeated_alpha]
        change _ ≤ symanzikV _ (sdParamRepeat (p Q) j) (sdParamRepeat _ j) _
        rw [sd_paramRepeat_V]
        exact hQ _ (sd_paramMergedWeights_nonneg _ _ (simplexPoint_mem_stdSimplex hx).1)
          ((sd_paramMergedWeights_sum _ _).trans (simplexPoint_mem_stdSimplex hx).2) hU)
    dsimp only at hh
    rw [sd_canonical_repeated_alpha] at hh
    simpa only [sdParamWordValue, ↓reduceIte] using hh

end QED.ChainProof.SetDWard

end
