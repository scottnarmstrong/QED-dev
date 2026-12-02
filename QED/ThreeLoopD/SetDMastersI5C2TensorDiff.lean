/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Tensor

/-!
# Grouped derivatives of tensor terms

The derivative is a sum of the seven radial kernels. Each kernel's
coefficient is a shorter tensor expression, obtained by either
dropping the radial head or applying one outer deletion.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2TensorTerm

open I5C2Pole

/-- All the possible factors of tensor derivatives. -/
@[expose] def scaleAlphabet : List I5C2ScaleLetter :=
  [.zero, .one, .negOne, .posI, .negI, .quadPos, .quadNeg]

/-- Add one deleted outer term with its kernel and weight. -/
@[expose] def edgeTerm (p : I5C2TensorTerm) (q : ScaleStep) :
    I5C2ScaleLetter × I5C2TensorTerm :=
  (q.2.1, p.1 * (q.1 : ℚ), p.2.1, p.2.2.1, q.2.2)

/-- The signed derivative terms prior to grouping by their radial kernel. -/
@[expose] def derivativeTerms (p : I5C2TensorTerm) : List (I5C2ScaleLetter × I5C2TensorTerm) :=
  (match p.2.2.1 with
    | [] => []
    | a :: w => [(a, p.1, p.2.1, w, p.2.2.2)]) ++
  (scaleEndpointSteps p.2.2.2).map (edgeTerm p)

/-- Select derivative terms with a given radial kernel. -/
@[expose] def termsForLetter (a : I5C2ScaleLetter)
    (L : List (I5C2ScaleLetter × I5C2TensorTerm)) : List I5C2TensorTerm :=
  (L.filter fun p => decide (p.1 = a)).map Prod.snd

/-- Collected coefficient of one radial kernel in the derivative. -/
@[expose] def derivativeBucket (L : List I5C2TensorTerm) (a : I5C2ScaleLetter) :
    List I5C2TensorTerm :=
  normalize (termsForLetter a (L.flatMap derivativeTerms))

private noncomputable def evalDerivTerms (ρ : ℂ) (s : ℝ)
    (L : List (I5C2ScaleLetter × I5C2TensorTerm)) : ℂ :=
  (L.map (fun p => p.1.kernel s * termValue ρ s p.2)).sum

private theorem evalDerivTerms_append (ρ : ℂ) (s : ℝ)
    (L M : List (I5C2ScaleLetter × I5C2TensorTerm)) :
    evalDerivTerms ρ s (L ++ M) = evalDerivTerms ρ s L + evalDerivTerms ρ s M := by
  simp only [evalDerivTerms, List.map_append, List.sum_append]

private theorem evalDerivTerms_edge (ρ : ℂ) (s : ℝ) (p : I5C2TensorTerm) (L : List ScaleStep) :
    evalDerivTerms ρ s (L.map (edgeTerm p)) =
      coefficient ρ p * scaleIterated p.2.2.1 s *
        evalScaleSteps s L (fun w => iterated s w 1) := by
  induction L with
  | nil => simp [evalDerivTerms, evalScaleSteps]
  | cons q L ih =>
    simp only [evalDerivTerms, evalScaleSteps, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [termValue, edgeTerm, coefficient, Rat.cast_mul, Rat.cast_intCast]
    ring

private theorem hasDerivAt_termValue {s : ℝ} (hs : s ∈ Ioo 0 1) (ρ : ℂ)
    (p : I5C2TensorTerm) (hc : ∀ u, p.2.2.2 ≠ .one :: u) :
    HasDerivAt (fun x => termValue ρ x p) (evalDerivTerms ρ s (derivativeTerms p)) s := by
  rcases p with ⟨c,m,w,u⟩
  have hO := hasDerivAt_iterated_param_one u hs hc
  rw [iteratedOneDerivative_eq_scaleEndpointSteps hs u hc] at hO
  rw [derivativeTerms, evalDerivTerms_append, evalDerivTerms_edge]
  cases w with
  | nil =>
    have hR : HasDerivAt (scaleIterated []) 0 s := hasDerivAt_const s 1
    apply ((hR.const_mul _).mul hO).congr_deriv
    simp [evalDerivTerms]
  | cons a w =>
    have hR := hasDerivAt_scaleIterated_cons a w hs
    apply ((hR.const_mul _).mul hO).congr_deriv
    simp only [evalDerivTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, termValue]
    have he : coefficient ρ (c, m, w, u) = coefficient ρ (c, m, a :: w, u) := rfl
    rw [he]
    ring

private theorem hasDerivAt_eval_derivativeTerms {s : ℝ} (hs : s ∈ Ioo 0 1) (ρ : ℂ)
    (L : List I5C2TensorTerm) (hL : L.all ready = true) :
    HasDerivAt (fun x => eval ρ x L) (evalDerivTerms ρ s (L.flatMap derivativeTerms)) s := by
  induction L with
  | nil => exact hasDerivAt_const s 0
  | cons p L ih =>
    have hb := Bool.and_eq_true_iff.mp (show ready p && L.all ready = true from hL)
    have h := (hasDerivAt_termValue hs ρ p (ready_convergent hb.1)).fun_add (ih hb.2)
    rw [List.flatMap_cons, evalDerivTerms_append]
    exact h

private theorem eval_termsForLetter_cons (ρ : ℂ) (s : ℝ) (a b : I5C2ScaleLetter)
    (p : I5C2TensorTerm) (L : List (I5C2ScaleLetter × I5C2TensorTerm)) :
    eval ρ s (termsForLetter a ((b,p) :: L)) =
      (if b = a then termValue ρ s p else 0) + eval ρ s (termsForLetter a L) := by
  by_cases h : b = a <;> simp [termsForLetter, h, eval]

private theorem evalDerivTerms_eq_grouped (ρ : ℂ) (s : ℝ)
    (L : List (I5C2ScaleLetter × I5C2TensorTerm)) :
    evalDerivTerms ρ s L =
      (scaleAlphabet.map (fun a => a.kernel s * eval ρ s (termsForLetter a L))).sum := by
  induction L with
  | nil => simp [evalDerivTerms, scaleAlphabet, termsForLetter, eval]
  | cons p L ih =>
    rcases p with ⟨a,p⟩
    change a.kernel s * termValue ρ s p + evalDerivTerms ρ s L = _
    rw [ih]
    simp only [scaleAlphabet, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      eval_termsForLetter_cons]
    cases a <;> simp <;> ring

/-- If all grouped coefficients vanish, then the tensor expression has derivative zero. -/
theorem hasDerivAt_eval_zero_of_buckets {s : ℝ} (hs : s ∈ Ioo 0 1) (ρ : ℂ)
    (L : List I5C2TensorTerm) (hL : L.all ready = true)
    (h : ∀ a ∈ scaleAlphabet, eval ρ s (derivativeBucket L a) = 0) :
    HasDerivAt (fun x => eval ρ x L) 0 s := by
  have hd := hasDerivAt_eval_derivativeTerms hs ρ L hL
  rw [evalDerivTerms_eq_grouped] at hd
  refine hd.congr_deriv (List.sum_eq_zero fun b hb => ?_)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  have he := h a ha
  rw [derivativeBucket, eval_normalize] at he
  rw [he, mul_zero]

end QED.ThreeLoopD.I5C2TensorTerm
