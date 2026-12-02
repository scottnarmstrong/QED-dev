/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterExactAtoms
public import QED.ThreeLoopD.SetDMastersI5C2OuterPolylog
import QED.Polylog.ExtraIntegrals

/-!
# Outer words for the triangle polylogarithms

The differential rules determine the words recursively. The constant
terms are the values of the positive polylogarithms at one when
the argument tends to one.
-/

public section

open Set Real Filter Topology QED.Polylog
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2OuterArgument

open I5C2OuterFactor I5C2Pole I5C2OuterTerm

/-- True for arguments that approach one at the outer base. -/
@[expose] def hasOneBase : I5C2OuterArgument → Bool
  | .oneSubCut | .z | .w => true
  | _ => false

/-- The selected dilogarithm, with its argument parameterized by magnitude. -/
@[expose] noncomputable def polylog2 (a : I5C2OuterArgument) : ℝ → ℝ :=
  if negative a then i5C2NegLi2 else Li₂

/-- The selected trilogarithm, with its argument parameterized by magnitude. -/
@[expose] noncomputable def polylog3 (a : I5C2OuterArgument) : ℝ → ℝ :=
  if negative a then i5C2NegLi3 else Li₃

/-- Constant part of the expansion, present only for arguments with limit one. -/
@[expose] def baseTerms (a : I5C2OuterArgument) (c : I5C2OuterScalar) : List I5C2OuterTerm :=
  if hasOneBase a then const 1 [c] else []

/-- The signed complement logarithm that occurs in the dilogarithm derivative. -/
@[expose] def dilogLogWords (a : I5C2OuterArgument) : List I5C2OuterTerm :=
  scale (-1) (exactLog (complementFactors a))

/-- Dilogarithm word expansion with rational symbolic coefficients. -/
@[expose] def words2 (a : I5C2OuterArgument) : List I5C2OuterTerm :=
  baseTerms a .zetaTwo ++ prepend (exactLetters (argFactors a)) (dilogLogWords a)

/-- Trilogarithm word expansion with rational symbolic coefficients. -/
@[expose] def words3 (a : I5C2OuterArgument) : List I5C2OuterTerm :=
  baseTerms a .zetaThree ++ prepend (exactLetters (argFactors a)) (words2 a)

private theorem eval_baseTerms (s v : ℝ) (a : I5C2OuterArgument) (c : I5C2OuterScalar) :
    eval s v (baseTerms a c) = if hasOneBase a then I5C2OuterScalar.value s c else 0 := by
  unfold baseTerms
  split
  · simp [eval_const]
  · rfl

private theorem eval_dilogLogWords {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterArgument) :
    ((-log (if negative a then 1 + arg s v a else 1 - arg s v a) : ℝ) : ℂ) =
      evalDeletions s (specialize s (dilogLogWords a)) v := by
  change _ = eval s v (dilogLogWords a)
  rw [Complex.ofReal_neg, complement_eq_factorProduct hs hv, dilogLogWords, eval_scale,
    exactLog_eq hs hv]
  simp

private theorem outer_polylog_tendsto {s : ℝ} (hs : s ∈ Ioo 0 1) (a : I5C2OuterArgument)
    {F : ℝ → ℝ} (hF : ContinuousOn F (if negative a then Ici 0 else Icc (-1 : ℝ) 1)) :
    Tendsto (fun v => (F (arg s v a) : ℂ)) (𝓝[>] 0) (𝓝 (F (base a) : ℂ)) := by
  apply Filter.tendsto_ofReal_iff.2
  have ht := tendsto_arg_zero s a
  cases hn : negative a
  · have hb : base a ∈ Icc (-1 : ℝ) 1 := by cases a <;> norm_num [base]
    have hc : ContinuousOn F (Icc (-1 : ℝ) 1) := by simpa [hn] using hF
    apply (hc (base a) hb).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
    have h := arg_mem_Ioo hs hv hn
    exact ⟨by linarith [h.1], h.2.le⟩
  · have hb : base a ∈ Ici (0 : ℝ) := by cases a <;> norm_num [base]
    have hc : ContinuousOn F (Ici 0) := by simpa [hn] using hF
    apply (hc (base a) hb).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv using (arg_pos hs hv a).le

private theorem outer_polylog2_base {s : ℝ} (hs : s ∈ Ioo 0 1) (a : I5C2OuterArgument) :
    Tendsto (fun v => (polylog2 a (arg s v a) : ℂ)) (𝓝[>] 0)
      (𝓝 (if hasOneBase a then ((π ^ 2 / 6 : ℝ) : ℂ) else 0)) := by
  have ht := outer_polylog_tendsto hs a (F := polylog2 a)
  cases a <;>
    simp only [hasOneBase, base, polylog2, negative, Bool.false_eq_true, ite_false, ite_true]
      at ht ⊢
  all_goals first
    | simpa [Li₂_one] using ht continuousOn_Li₂
    | simpa [i5C2NegLi2_zero] using ht continuousOn_i5C2NegLi2

private theorem outer_polylog3_base {s : ℝ} (hs : s ∈ Ioo 0 1) (a : I5C2OuterArgument) :
    Tendsto (fun v => (polylog3 a (arg s v a) : ℂ)) (𝓝[>] 0)
      (𝓝 (if hasOneBase a then (zeta3 : ℂ) else 0)) := by
  have ht := outer_polylog_tendsto hs a (F := polylog3 a)
  cases a <;>
    simp only [hasOneBase, base, polylog3, negative, Bool.false_eq_true, ite_false, ite_true]
      at ht ⊢
  all_goals first
    | simpa [Li₃_one] using ht continuousOn_Li₃
    | simpa [i5C2NegLi3_zero] using ht continuousOn_i5C2NegLi3

private theorem log_arg_words {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterArgument) :
    (log (arg s v a) : ℂ) = evalDeletions s ((factorLogConstant s (argFactors a), []) ::
      (factorLogWeights (argFactors a)).map fun k => (k.1, [k.2])) v := by
  rw [arg_eq_factorProduct hs hv a, log_factorProduct hs hv]

private theorem prefix2_words_nonzero (s : ℝ) (a : I5C2OuterArgument)
    (p : ℂ × List I5C2Pole)
    (hp : p ∈ prependWeights (factorLogWeights (argFactors a)) (specialize s (dilogLogWords a))) :
    ¬ AllZero (p.2.map shadow) := by
  have h : ((prependWeights (factorLogWeights (argFactors a)) (specialize s (dilogLogWords a))).map
      Prod.snd).all (fun w => decide (¬ AllZero (w.map shadow))) = true := by
    cases a <;> rfl
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map_of_mem hp))

private theorem prefix3_words_nonzero (s : ℝ) (a : I5C2OuterArgument)
    (p : ℂ × List I5C2Pole)
    (hp : p ∈ prependWeights (factorLogWeights (argFactors a)) (specialize s (words2 a))) :
    ¬ AllZero (p.2.map shadow) := by
  have h : ((prependWeights (factorLogWeights (argFactors a)) (specialize s (words2 a))).map
      Prod.snd).all (fun w => decide (¬ AllZero (w.map shadow))) = true := by
    cases a <;> rfl
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map_of_mem hp))

private theorem eval_base_prepend (s v : ℝ) (a : I5C2OuterArgument) (c : I5C2OuterScalar)
    (L : List I5C2OuterTerm) :
    eval s v (baseTerms a c ++ prepend (exactLetters (argFactors a)) L) =
      evalDeletions s ((if hasOneBase a then I5C2OuterScalar.value s c else 0, []) ::
        prependWeights (factorLogWeights (argFactors a)) (specialize s L)) v := by
  rw [eval_append, eval_baseTerms, eval, specialize_prefix, specialize_exactLetters]
  simp only [evalDeletions, List.map_cons, List.sum_cons, iterated_nil, mul_one]

theorem polylog2_eq_words2 {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterArgument) :
    (polylog2 a (arg s v a) : ℂ) = eval s v (words2 a) := by
  rw [words2, eval_base_prepend, I5C2OuterScalar.value]
  apply outerPrimitive_eq_weightedWords (G := fun x => -log (if negative a then 1 + x else 1 - x))
    hs hv (fun t ht => arg_pos hs ht a) (fun t ht => log_arg_words hs ht a)
    _ (fun t ht => eval_dilogLogWords hs ht a) (outer_polylog2_base hs a)
    (prefix2_words_nonzero s a)
  intro t ht
  cases hn : negative a
  · simp only [polylog2, hn, Bool.false_eq_true, ite_false]
    exact hasDerivAt_Li₂' (arg_mem_Ioo hs ht hn)
  · simp only [polylog2, hn, ite_true]
    exact hasDerivAt_i5C2NegLi2 (arg_pos hs ht a)

theorem polylog3_eq_words3 {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterArgument) :
    (polylog3 a (arg s v a) : ℂ) = eval s v (words3 a) := by
  rw [words3, eval_base_prepend, I5C2OuterScalar.value]
  apply outerPrimitive_eq_weightedWords hs hv (fun t ht => arg_pos hs ht a)
    (fun t ht => log_arg_words hs ht a) _
    (fun t ht => polylog2_eq_words2 hs ht a) (outer_polylog3_base hs a)
    (prefix3_words_nonzero s a)
  intro t ht
  cases hn : negative a
  · simp only [polylog2, polylog3, hn, Bool.false_eq_true, ite_false]
    exact hasDerivAt_Li₃' (arg_mem_Ioo hs ht hn)
  · simp only [polylog2, polylog3, hn, ite_true]
    exact hasDerivAt_i5C2NegLi3 (arg_pos hs ht a)

end QED.ThreeLoopD.I5C2OuterArgument
