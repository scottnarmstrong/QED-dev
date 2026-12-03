/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6MovingHPLEndpoint

/-!
# Letters of the endpoint differential

Each pole difference has a logarithmic derivative in the fixed
alphabet. A deletion exposing a leading endpoint pole has zero
coefficient, so the endpoint differential closes on regular words.
-/

public section

open Set Real QED.Polylog.HPL

namespace QED.ThreeLoopE

open I6MovingLetter in
/-- Fixed letters and coefficients for a pole difference. -/
@[expose] def i6PairForms : I6MovingLetter → I6MovingLetter → List (ℚ × I6MovingLetter)
  | zero, negShare | negShare, zero => [(1, I6MovingLetter.zero)]
  | zero, negInvShare | negInvShare, zero => [(-1, I6MovingLetter.zero)]
  | one, negShare | negShare, one => [(1, I6MovingLetter.negShare)]
  | one, negInvShare | negInvShare, one => [(1, I6MovingLetter.negShare), (-1, I6MovingLetter.zero)]
  | negShare, negInvShare | negInvShare, negShare =>
    [(1, I6MovingLetter.one), (1, I6MovingLetter.negShare), (-1, I6MovingLetter.zero)]
  | _, _ => []

/-- A fixed differential form as a function of the share. -/
@[expose] noncomputable def i6PairFormValue (s : ℝ) (fs : List (ℚ × I6MovingLetter)) : ℝ :=
  (fs.map fun f => (f.1 : ℝ) * f.2.kernel 1 s).sum

private theorem i6_pairForms_value {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (a b : I6MovingLetter) :
    i6PairFormValue s (i6PairForms a b) = a.pair s b := by
  have h0 := hs.1
  have h1 := sub_pos.mpr hs.2
  have h2 : 0 < 1 + s := by positivity
  have h3 : 0 < s⁻¹ - s := by
    have hi := (one_lt_inv₀ h0).2 hs.2
    linarith [hs.2]
  have h4 : 0 < 1 - s ^ 2 := by nlinarith only [mul_pos h1 h2]
  have h5 : -1 - s ≠ 0 := by linarith
  have h6 : -1 + s ^ 2 ≠ 0 := by linarith
  have h7 : -1 + s ≠ 0 := by linarith
  cases a <;> cases b <;>
    simp [i6PairForms, i6PairFormValue, I6MovingLetter.pair, I6MovingLetter.velocity,
      I6MovingLetter.location, I6MovingLetter.kernel] <;>
      field_simp [h0.ne', h1.ne', h2.ne', h3.ne', h4.ne', h5, h6] <;> ring
  all_goals (field_simp [h4.ne', h5, h6, h7]; ring)

/-- Fixed forms and shortened words for each deletion. -/
@[expose] def i6EndpointPairTerms (p : I6MovingLetter) :
    List I6MovingLetter → List (List (ℚ × I6MovingLetter) × List I6MovingLetter)
  | [] => []
  | a :: w =>
    let b := w.headD I6MovingLetter.zero
    ((if p = b then [] else
        i6PairForms p a ++ (i6PairForms a b).map (fun c => (-c.1,c.2))), w) ::
      ((i6EndpointPairTerms a w).map (fun c => (c.1,a :: c.2)))

private theorem i6_form_neg (s : ℝ) (f : List (ℚ × I6MovingLetter)) :
    i6PairFormValue s (f.map fun c => (-c.1,c.2)) = -i6PairFormValue s f := by
  induction f with
  | nil => simp [i6PairFormValue]
  | cons c cs ih =>
    simp only [i6PairFormValue, List.map_cons, List.sum_cons, Rat.cast_neg, neg_mul] at ih ⊢
    rw [ih]
    ring

/-- Evaluating the fixed forms gives the coefficients of the moving-word derivative. -/
theorem i6_endpointPairTerms_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (p : I6MovingLetter) (w : List I6MovingLetter) :
    (i6EndpointPairTerms p w).map (fun c => (i6PairFormValue s c.1, c.2)) =
      i6MovingPairTerms s p w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    simp only [i6EndpointPairTerms, i6MovingPairTerms, List.map_cons, List.map_map]
    congr 1
    · congr 1
      by_cases hp : p = w.headD I6MovingLetter.zero
      · rw [ite_eq_left hp, hp, I6MovingLetter.pair_comm s (w.headD I6MovingLetter.zero) a,
          sub_self]
        rfl
      · rw [ite_eq_right hp]
        rw [show ∀ u v : List (ℚ × I6MovingLetter), i6PairFormValue s (u ++ v) =
            i6PairFormValue s u + i6PairFormValue s v from
              fun u v => by simp [i6PairFormValue],
          i6_form_neg, i6_pairForms_value hs, i6_pairForms_value hs, sub_eq_add_neg]
    · rw [← ih a, List.map_map]
      rfl

/-- Every deletion removes exactly one letter. -/
theorem i6_endpointPairTerms_length (p : I6MovingLetter) (w : List I6MovingLetter)
    (c : List (ℚ × I6MovingLetter) × List I6MovingLetter) (hc : c ∈ i6EndpointPairTerms p w) :
    c.2.length + 1 = w.length := by
  induction w generalizing p c with
  | nil => simp [i6EndpointPairTerms] at hc
  | cons a w ih =>
    rw [i6EndpointPairTerms, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨d,hd,rfl⟩
    · rfl
    · simpa only [List.length_cons] using congrArg (· + 1) (ih a d hd)

/-- No nonzero endpoint coefficient multiplies a word with a leading endpoint pole. -/
theorem i6_endpointPairTerms_regular (w : List I6MovingLetter)
    (hw : w.head? ≠ some I6MovingLetter.one)
    (c : List (ℚ × I6MovingLetter) × List I6MovingLetter)
    (hc : c ∈ i6EndpointPairTerms I6MovingLetter.one w) (hf : c.1 ≠ []) :
    c.2.head? ≠ some I6MovingLetter.one := by
  cases w with
  | nil => simp [i6EndpointPairTerms] at hc
  | cons a w =>
    rw [i6EndpointPairTerms, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨d,hd,rfl⟩
    · intro he
      have hh : w.headD I6MovingLetter.zero = I6MovingLetter.one := by
        cases w <;> simp_all
      exact hf (ite_eq_left hh.symm)
    · simpa using hw

end QED.ThreeLoopE
