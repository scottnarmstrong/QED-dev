/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterMoments
public import QED.ThreeLoopD.SetDMastersI5C2OuterResidues
public import QED.ThreeLoopD.SetDMastersI5C2OuterFTC
import QED.ThreeLoopD.SetDMastersI5C2AngOffDiag
import QED.ThreeLoopD.SetDMastersI5C2Outer
import QED.ThreeLoopD.SetDMastersI5C2TriLog

/-!
# Outer word primitive of the I5 coefficient

Collect the outer density by its five rational prefactors. Partial
fractions turn each prefactor into a weighted sum of pole kernels.
Prepending those letters yields the primitive of the density.
-/

public section

open Set Real QED.Polylog MeasureTheory

namespace QED.ThreeLoopD

open I5C2Pole I5C2OuterFactor I5C2OuterArgument I5C2OuterTerm

/-- A word without a scalar prefactor. -/
@[expose] def i5C2OuterSingleWord (w : List I5C2Pole) : List I5C2OuterTerm := [(1, [], w)]

/-- Sum over the conjugate pair with a specified first letter. -/
@[expose] def i5C2OuterPairWords (a : I5C2Pole) : List I5C2OuterTerm :=
  i5C2OuterSingleWord [a, .posImag] ++ i5C2OuterSingleWord [a, .negImag]

/-- Word sum multiplying the prefactor without a first-moment carrier. -/
@[expose] def i5C2OuterGroupBase : List I5C2OuterTerm :=
  outerMoment2Words ++ scale (-4) (mul (const 1 [.logTwo]) outerMoment1Words) ++
    mul (const (-4) [.logTwo, .logTwo] ++ const (-2) [.zetaTwo]) (argLog .cut)

/-- Word sum multiplying the first-moment carrier at the upper endpoint. -/
@[expose] def i5C2OuterGroupCarrier : List I5C2OuterTerm :=
  let L0 := const 1 [.logOneAddP]
  let L1 := exactLog [(.b, 1)]
  let l := const 1 [.logTwo]
  let Q := argLog .cut
  let W := i5C2OuterSingleWord [.negInv, .negInv] ++ i5C2OuterSingleWord [.one, .negInv] ++
    mul L0 (i5C2OuterSingleWord [.negInv] ++ i5C2OuterSingleWord [.one])
  let J := i5C2OuterPairWords .negInv ++ scale (-1) (i5C2OuterPairWords .one)
  mul (L0 ++ L1) outerMoment1Words ++
    mul (const (-1) [.negLi2P] ++ scale (-1) (mul L0 L0) ++ scale 2 (mul l L0) ++
      scale 2 (mul l L1) ++ scale (-1) W ++ scale (-2) J) Q

/-- Word sum multiplying the diagonal first-moment carrier. -/
@[expose] def i5C2OuterGroupDiagonal : List I5C2OuterTerm :=
  let L2 := complementLog .r
  scale 2 (mul L2 outerMoment1Words) ++
    mul (scale 4 (mul (const 1 [.logTwo]) L2) ++ scale (-4) (mul L2 L2)) (argLog .cut)

/-- Word sum of the remaining off-diagonal imaginary-pole contribution. -/
@[expose] def i5C2OuterGroupImag : List I5C2OuterTerm :=
  mul (i5C2OuterPairWords .zero) (argLog .cut)

/-- Word sum multiplying the diagonal dilogarithm prefactor. -/
@[expose] def i5C2OuterGroupDilog : List I5C2OuterTerm :=
  mul (words2 .r) (argLog .cut)

/-- A list of weighted letters and the word sum multiplying their kernels. -/
abbrev I5C2OuterGroup := List (ℚ × List I5C2OuterScalar × I5C2Pole) × List I5C2OuterTerm

/-- The five analytically grouped coefficient contributions. -/
@[expose] def i5C2OuterGroups : List I5C2OuterGroup :=
  [ ([(1 / 2, [], .negInv)], i5C2OuterGroupBase)
  , ([(1, [], .negInv), (-1, [], .one)], i5C2OuterGroupCarrier)
  , ([(-1, [], .zero), (1, [], .one), (1, [], .negInv)], i5C2OuterGroupDiagonal)
  , ([(2, [.residueRatio], .one), (-2, [.residueRatio], .negInv)], i5C2OuterGroupImag)
  , ([(2, [], .zero), (-3, [], .one), (1, [.residueRatio], .one), (-3, [], .negInv),
        (-1, [.residueRatio], .negInv)], i5C2OuterGroupDilog) ]

/-- The primitive obtained by prepending the partial fraction kernels. -/
@[expose] def i5C2OuterPrimitiveWords : List I5C2OuterTerm :=
  i5C2OuterGroups.flatMap (fun p => I5C2OuterTerm.prepend p.1 p.2)

private noncomputable def evalOuterGroups (s v : ℝ) (L : List I5C2OuterGroup) : ℂ :=
  (L.map (fun p => evalKernelWeights s (specializeLetters s p.1) v * eval s v p.2)).sum

private theorem hasDerivAt_evalOuterGroups {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (L : List I5C2OuterGroup) :
    HasDerivAt (fun x => eval s x (L.flatMap (fun p => I5C2OuterTerm.prepend p.1 p.2)))
      (evalOuterGroups s v L) v := by
  induction L with
  | nil => exact hasDerivAt_const v 0
  | cons p L ih =>
    have h := (hasDerivAt_eval_prefix hs hv p.1 p.2).fun_add ih
    simp only [evalOuterGroups, List.map_cons, List.sum_cons] at h ⊢
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun x => eval_append s x _ _

private theorem eval_outerSingleWord (s v : ℝ) (w : List I5C2Pole) :
    eval s v (i5C2OuterSingleWord w) = iterated s w v := by
  simp [i5C2OuterSingleWord, eval, specialize, coefficient, evalDeletions]

private theorem eval_outerPairWords (s v : ℝ) (a : I5C2Pole) :
    eval s v (i5C2OuterPairWords a) = i5C2AngImagPair s a v := by
  rw [i5C2OuterPairWords, eval_append, eval_outerSingleWord, eval_outerSingleWord, i5C2AngImagPair]

private theorem eval_outerLogB {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    eval s v (exactLog [(.b, 1)]) = (log (1 + s ^ 2 * v) : ℂ) := by
  rw [exactLog_eq hs hv]
  simp [factorProduct, value]

private theorem eval_outerDilogR {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    eval s v (words2 .r) = (Li₂ (-(s ^ 2 * v ^ 2)) : ℂ) := by
  have hp := arg_pos hs hv .r
  have hs0 := hs.1
  have hv0 := hv.1
  have h : s ^ 2 * v ^ 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨hp, (mul_le_mul_of_nonneg_right (show s ^ 2 ≤ 1 by nlinarith [hs.2])
      (sq_nonneg v)).trans (by nlinarith [hv.2])⟩
  rw [← polylog2_eq_words2 hs hv, show polylog2 .r = i5C2NegLi2 from rfl, arg,
    i5C2NegLi2_eq h]

private theorem eval_outerGroups_density {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    evalOuterGroups s v i5C2OuterGroups = i5C2OuterPoleTerms s v := by
  have hB := i5C2_outerBase_residues hs hv
  have hC := i5C2_outerCarrier_residues hs hv
  have hD := i5C2_outerDiagonal_residues hs hv
  have hI := i5C2_outerImag_residues hs hv
  have hL := i5C2_outerDilog_residues hs hv
  push_cast at hB hC hD hI hL
  simp only [evalOuterGroups, i5C2OuterGroups, i5C2OuterGroupBase, i5C2OuterGroupCarrier,
    i5C2OuterGroupDiagonal, i5C2OuterGroupImag, i5C2OuterGroupDilog, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalKernelWeights,
    specializeLetters, coefficient, List.prod_cons, List.prod_nil, mul_one,
    eval_append, eval_scale, eval_mul hs hv, eval_const, eval_outerMoment2Words hs hv,
    eval_outerMoment1Words hs hv, eval_argLog hs hv, eval_complementLog hs hv,
    eval_outerLogB hs hv, eval_outerSingleWord, eval_outerPairWords, eval_outerDilogR hs hv,
    negative, ite_true, show arg s v .cut = i5C2OuterCut s v from rfl,
    show arg s v .r = s ^ 2 * v ^ 2 from rfl,
    i5C2OuterPoleTerms, i5C2OuterAngular, I5C2OuterScalar.value]
  push_cast
  norm_num
  have hLog : (Real.log 2 : ℂ) = Complex.log 2 := by
    simpa only [Complex.ofReal_ofNat] using Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [← hLog]
  have hI' := hI
  have hL' := hL
  rw [I5C2OuterScalar.value] at hI' hL'
  push_cast at hI' hL'
  linear_combination
    -( (i5C2OuterMoment s v 2 : ℂ) - 4 * (log 2 : ℝ) * (i5C2OuterMoment s v 1 : ℂ) -
        (4 * ((log 2 : ℝ) : ℂ) ^ 2 + 2 * ((π : ℂ) ^ 2 / 6)) * (log (i5C2OuterCut s v) : ℂ)) * hB
    - (((log (1 + s ^ 2) : ℂ) + (log (1 + s ^ 2 * v) : ℂ)) *
          (i5C2OuterMoment s v 1 : ℂ) +
        (-(Li₂ (-s ^ 2) : ℂ) - (log (1 + s ^ 2) : ℂ) ^ 2 +
          2 * (log 2 : ℝ) * (log (1 + s ^ 2) : ℂ) +
          2 * (log 2 : ℝ) * (log (1 + s ^ 2 * v) : ℂ) -
          iterated s [.negInv, .negInv] v - iterated s [.one, .negInv] v -
          (log (1 + s ^ 2) : ℝ) * (iterated s [.negInv] v + iterated s [.one] v) -
          2 * (i5C2AngImagPair s .negInv v - i5C2AngImagPair s .one v)) *
          (log (i5C2OuterCut s v) : ℂ)) * hC
    - (2 * (log (1 + s ^ 2 * v ^ 2) : ℝ) * (i5C2OuterMoment s v 1 : ℂ) +
        (4 * (log 2 : ℝ) * (log (1 + s ^ 2 * v ^ 2) : ℂ) -
          4 * (log (1 + s ^ 2 * v ^ 2) : ℂ) ^ 2) * (log (i5C2OuterCut s v) : ℂ)) * hD
    - (i5C2AngImagPair s .zero v * (log (i5C2OuterCut s v) : ℂ)) * hI'
    - ((Li₂ (-(s ^ 2 * v ^ 2)) : ℂ) * (log (i5C2OuterCut s v) : ℂ)) * hL'

theorem hasDerivAt_i5C2OuterPrimitiveWords {s v : ℝ} (hs : s ∈ Ioo 0 1)
    (hv : v ∈ Ioo 0 1) :
    HasDerivAt (fun x => eval s x i5C2OuterPrimitiveWords) (i5C2KernelV (s ^ 2) v : ℂ) v := by
  rw [i5C2_kernelV_eq_pole_terms hs hv, ← eval_outerGroups_density hs hv]
  exact hasDerivAt_evalOuterGroups hs hv i5C2OuterGroups

theorem integral_i5C2KernelV_eq_word_constants {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (∫ v in (0 : ℝ)..1, (i5C2KernelV (s ^ 2) v : ℂ)) =
      wordUpperConstant s (specialize s i5C2OuterPrimitiveWords) -
        wordConstant (specialize s i5C2OuterPrimitiveWords) := by
  have hsq : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  apply integral_of_evalDeletions_derivative hs
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (integrableOn_i5C2KernelV hsq).ofReal
  · exact fun v hv => hasDerivAt_i5C2OuterPrimitiveWords hs hv

end QED.ThreeLoopD
