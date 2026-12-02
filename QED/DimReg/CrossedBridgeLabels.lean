/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.CrossedBridge
public import QED.DimReg.CrossedBridgeScalar
public import QED.DimReg.CrossedBridgeNumerator1
public import QED.DimReg.CrossedBridgeNumerator2
import Mathlib.Tactic.Ring

/-!
# The scalar-label sum of the crossed ladder

The quartic and contracted trace numerators give labels at dimensions
`d + 8` and `d + 6`. The self-energy sign is positive for the first
numerator and negative for the second. The coefficients include the
factorials of the monomial powers and the common factor (1/2).
-/

public section

open Complex Filter MeasureTheory Topology

namespace QED.DimReg.CrossedBridge

open TwoLoopSESector QED.DimReg.TwoLoopBridgeX QED.DimReg.LPChange
open QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitXClose
open QED.Integration.Feynman (simplexPoint simplexSet)

/-- The coefficient of one simplex monomial in the dimension polynomial. -/
@[expose] noncomputable def crossedDimensionCoeff (d : ℂ) (t : DimensionTerm) : ℂ :=
  ∑ k : Fin 4, (t.1 k : ℂ) * ((4 - d) / 2) ^ k.val

/-- One scalar label contribution, including the integer Gamma factors. -/
@[expose] noncomputable def crossedLabelTerm (m : ℕ) (d : ℂ) (t : DimensionTerm) : ℂ :=
  crossedDimensionCoeff d t * (∏ i, ((t.2.1 i).factorial : ℂ)) / 2 *
    val (crossedLabel t.2.1) (crossedShift m d)

/-- The two sums of scalar values for the crossed trace. -/
@[expose] noncomputable def crossedLabelCombination (d : ℂ) : ℂ :=
  (xNumeratorTerms1.map (crossedLabelTerm 2 d)).sum +
    (xNumeratorTerms2.map (crossedLabelTerm 1 d)).sum

private noncomputable def crossedWeight (m : ℕ) (d : ℂ) (z : Fin 5 → ℝ) : ℂ :=
  (gXU (z 0) (z 1) (z 2) (z 3) (z 4) : ℂ) ^ (2 - 3 * d / 2) *
    (gXEn (z 0) (z 1) (z 2) (z 3) (z 4) : ℂ) ^ (d - (↑m + 4))

private noncomputable def crossedListKernel (m : ℕ) (d : ℂ) (L : List DimensionTerm)
    (y : Fin 4 → ℝ) : ℂ :=
  evalDimensionTerms L ((4 - d) / 2) (simplexPoint y) * crossedWeight m d (simplexPoint y)

private theorem listKernel_cons (m : ℕ) (d : ℂ) (t : DimensionTerm) (L : List DimensionTerm) :
    crossedListKernel m d (t :: L) =
      fun y => crossedDimensionCoeff d t * crossedMonomialKernel m t.2.1 d (simplexPoint y) +
        crossedListKernel m d L y := by
  funext y
  simp only [crossedListKernel, evalDimensionTerms, List.map_cons, List.sum_cons,
    crossedDimensionCoeff, crossedWeight, crossedMonomialKernel]
  ring

private theorem labelList_eq_integral {m : ℕ} (hm : 0 < m) {d : ℂ}
    (hd : ‖d - 4‖ ≤ 1 / 100) (hirr : Irr d) (L : List DimensionTerm)
    (hL : L.all (fun t => crossedLabelOK m t.2.1) = true) :
    IntegrableOn (crossedListKernel m d L) (simplexSet 4) ∧
      (L.map (crossedLabelTerm m d)).sum =
        ((-1 : ℂ) ^ (3 * (m : ℤ) + 8) * Gamma (↑m + 4 - d) / 2) *
          ∫ y in simplexSet 4, crossedListKernel m d L y := by
  induction L with
  | nil =>
    have hzero : crossedListKernel m d [] = 0 := by
      funext y
      simp [crossedListKernel, evalDimensionTerms]
    rw [hzero]
    simp [IntegrableOn]
  | cons t L ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hL
    obtain ⟨hit, hval⟩ := val_crossedMonomial hm hL.1 hd hirr
    obtain ⟨hiL, heL⟩ := ih hL.2
    have hc := hit.const_mul (crossedDimensionCoeff d t)
    rw [listKernel_cons]
    refine ⟨hc.add hiL, ?_⟩
    rw [List.map_cons, List.sum_cons, heL, integral_add hc hiL, integral_const_mul]
    unfold crossedLabelTerm
    have h := congrArg (fun w : ℂ => crossedDimensionCoeff d t / 2 * w) hval
    linear_combination h

private theorem crossedWeight_eq (m : ℕ) (d : ℂ) {U H : ℝ} (hU : 0 < U) (hH : 0 < H) :
    (U : ℂ) ^ (-(d / 2)) * (↑(H / U) : ℂ) ^ (d - (↑m + 4)) / (U : ℂ) ^ (m + 2) =
      (U : ℂ) ^ (2 - 3 * d / 2) * (H : ℂ) ^ (d - (↑m + 4)) := by
  rw [← cpow_natCast, cpow_ofReal_pos hU, cpow_ofReal_pos (div_pos hH hU),
    cpow_ofReal_pos hU, cpow_ofReal_pos hU, cpow_ofReal_pos hH,
    ← exp_add, ← exp_sub, ← exp_add, Real.log_div hH.ne' hU.ne']
  congr 1
  push_cast
  ring

private theorem xTermS_as_labelKernels (d : ℂ) :
    xTermS d =ᵐ[volume.restrict (simplexSet 4)] fun y =>
      Gamma (6 - d) / 2 * crossedListKernel 2 d xNumeratorTerms1 y -
        Gamma (5 - d) / 2 * crossedListKernel 1 d xNumeratorTerms2 y := by
  filter_upwards [QED.TwoLoop.UnitLGraphReduce.ae_simplexPoint_pos (by norm_num : 0 < 4)]
    with y hy
  let z := simplexPoint y
  have hg : gz (z 0) (z 1) (z 2) (z 3) (z 4) = z := by
    funext i
    fin_cases i <;> rfl
  have hU := gXU_pos (hy 0) (hy 1) (hy 2) (hy 3) (hy 4)
  have hH : 0 < gXEn (z 0) (z 1) (z 2) (z 3) (z 4) := by
    have := hy 0
    have := hy 1
    have := hy 2
    have := hy 3
    have := hy 4
    dsimp only [z] at *
    unfold gXEn
    positivity
  have hw₁ := crossedWeight_eq 2 d hU hH
  have hw₂ := crossedWeight_eq 1 d hU hH
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd,
    show (2 + 4 : ℂ) = 6 by norm_num, show (1 + 4 : ℂ) = 5 by norm_num] at hw₁ hw₂
  unfold xTermS xTermD crossedListKernel crossedWeight
  change _ = Gamma (6 - d) / 2 *
      (evalDimensionTerms xNumeratorTerms1 ((4 - d) / 2) z * _) -
        Gamma (5 - d) / 2 * (evalDimensionTerms xNumeratorTerms2 ((4 - d) / 2) z * _)
  rw [← hg, eval_xNumeratorTerms1, eval_xNumeratorTerms2]
  simp only [Nat.cast_ofNat, Nat.cast_one, show (2 + 4 : ℂ) = 6 by norm_num,
    show (1 + 4 : ℂ) = 5 by norm_num]
  unfold gXE
  rw [← hw₁, ← hw₂]
  ring

/-- At irrational dimensions in the common convergence disc, the continued
crossed-ladder label sum is the integral of the merged simplex integrand. -/
theorem crossedLabelCombination_eq_integral_xTermS {d : ℂ}
    (hd : ‖d - 4‖ ≤ 1 / 100) (hirr : Irr d) :
    crossedLabelCombination d = ∫ y in simplexSet 4, xTermS d y := by
  obtain ⟨h₁, e₁⟩ := labelList_eq_integral (by decide : 0 < 2) hd hirr
    xNumeratorTerms1 xNumeratorTerms1_labels
  obtain ⟨h₂, e₂⟩ := labelList_eq_integral (by decide : 0 < 1) hd hirr
    xNumeratorTerms2 xNumeratorTerms2_labels
  have hs₁ : (-1 : ℂ) ^ (3 * ((2 : ℕ) : ℤ) + 8) = 1 := by norm_num
  have hs₂ : (-1 : ℂ) ^ (3 * ((1 : ℕ) : ℤ) + 8) = -1 := by norm_num
  rw [crossedLabelCombination, e₁, e₂, hs₁, hs₂,
    integral_congr_ae (xTermS_as_labelKernels d),
    integral_sub (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, neg_one_mul,
    show (2 + 4 : ℂ) = 6 by norm_num, show (1 + 4 : ℂ) = 5 by norm_num]
  ring

/-- The continued crossed-ladder scalar combination tends to the model's integral. -/
theorem tendsto_crossedLabelCombination :
    Tendsto crossedLabelCombination (𝓝[{d : ℂ | Irr d}] 4)
      (𝓝 ((∫ y in simplexSet 4, crossedZero (simplexPoint y) : ℝ) : ℂ)) := by
  have hr := (eventually_norm_sub_lt (4 : ℂ) (show (0 : ℝ) < 1 / 100 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s := {d : ℂ | Irr d}))
  have hi : ∀ᶠ d : ℂ in 𝓝[{d : ℂ | Irr d}] 4, Irr d := self_mem_nhdsWithin
  apply (tendsto_integral_xTermS.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hr, hi] with d hd hd'
  exact (crossedLabelCombination_eq_integral_xTermS hd.le hd').symm

end QED.DimReg.CrossedBridge
