/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RadialHyperlog
public import QED.ThreeLoopE.SetEMastersI1RadialRational

/-!
# Finite iterated-logarithm primitives

Partial fractions and integration by parts give a primitive for one
rational coefficient times one word. Integration adds at most one letter
and preserves the finite set of possible poles.
-/

public section

open Polynomial Set
open scoped BigOperators

namespace QED.ThreeLoopE

/-- Rational coefficient and word of one summand in a radial primitive. -/
structure I1RadialWord where
  numerator : ℝ[X]
  order : ℝ → ℕ
  letters : List ℝ

/-- Evaluate a rational coefficient times one normalized word. -/
@[expose] noncomputable def i1RadialWordEval (S : Finset ℝ) (b : ℝ)
    (w : I1RadialWord) (x : ℝ) : ℝ :=
  (w.numerator.eval x / ∏ r ∈ S, (x-r)^w.order r) * i1RadialHyperlog b w.letters x

/-- A finite sum of rational coefficients times normalized words. -/
@[expose] noncomputable def i1RadialWordSum (S : Finset ℝ) (b : ℝ)
    (W : List I1RadialWord) (x : ℝ) : ℝ :=
  (W.map (fun w => i1RadialWordEval S b w x)).sum

/-- Negate a rational word without changing its letters. -/
@[expose] noncomputable def i1RadialWordNeg (w : I1RadialWord) : I1RadialWord :=
  { w with numerator := -w.numerator }

/-- The finite word sum commutes with negation of the rational coefficients. -/
theorem i1RadialWordSum_neg (S : Finset ℝ) (b x : ℝ) (W : List I1RadialWord) :
    i1RadialWordSum S b (W.map i1RadialWordNeg) x = -i1RadialWordSum S b W x := by
  induction W with
  | nil => simp [i1RadialWordSum]
  | cons w W ih =>
    have h : i1RadialWordEval S b (i1RadialWordNeg w) x = -i1RadialWordEval S b w x := by
      simp only [i1RadialWordEval, i1RadialWordNeg, eval_neg, neg_div, neg_mul]
    unfold i1RadialWordSum at *
    simp only [List.map_cons, List.sum_cons, h, ih, neg_add]

private noncomputable def i1RadialSimpleWords (S : Finset ℝ) (c : ℝ → ℝ) (w : List ℝ) :
    List I1RadialWord :=
  S.toList.map (fun r => ⟨C (c r), fun _ => 0, r::w⟩)

private theorem i1RadialWordSum_simple (S : Finset ℝ) (c : ℝ → ℝ) (b x : ℝ) (w : List ℝ) :
    i1RadialWordSum S b (i1RadialSimpleWords S c w) x =
      ∑ r ∈ S, c r * i1RadialHyperlog b (r::w) x := by
  simp only [i1RadialWordSum, i1RadialSimpleWords, List.map_map, Function.comp_def,
    i1RadialWordEval, eval_C, pow_zero, Finset.prod_const_one, div_one]
  rw [Finset.sum_map_toList]

/-- Evaluate a first summand separately. -/
theorem i1RadialWordSum_cons (S : Finset ℝ) (b x : ℝ)
    (w : I1RadialWord) (B : List I1RadialWord) :
    i1RadialWordSum S b (w::B) x = i1RadialWordEval S b w x + i1RadialWordSum S b B x := by
  simp [i1RadialWordSum]

/-- Concatenation of summand lists adds their evaluations. -/
theorem i1RadialWordSum_append (S : Finset ℝ) (b x : ℝ)
    (A B : List I1RadialWord) :
    i1RadialWordSum S b (A++B) x = i1RadialWordSum S b A x + i1RadialWordSum S b B x := by
  simp [i1RadialWordSum]

private theorem i1RadialWordEval_addOrder (S : Finset ℝ) {a x : ℝ} (ha : a ∈ S)
    (n : ℝ → ℕ) (Q : ℝ[X]) :
    Q.eval x/(∏ r ∈ S, (x-r)^(n r+(if r = a then 1 else 0))) =
      Q.eval x/(∏ r ∈ S, (x-r)^n r) * (x-a)⁻¹ := by
  classical
  have H : (∏ r ∈ S, (x-r)^(if r = a then (1 : ℕ) else 0)) = x-a := by
    refine (Finset.prod_eq_single_of_mem a ha ?_).trans ?_
    · intro r _ hra
      simp [hra]
    · simp
  simp_rw [pow_add, Finset.prod_mul_distrib, H, div_eq_mul_inv, mul_inv, mul_assoc]

/-- The antiderivative of a rational coefficient times a word is a finite sum of words. -/
theorem exists_i1RadialWordPrimitive (S : Finset ℝ) {l u b : ℝ} (hl : 0 ≤ l)
    (hb : b ∈ Ioo l u) (hs : ∀ r ∈ S, r ∉ Ioo l u)
    (n : ℝ → ℕ) (P : ℝ[X]) (w : List ℝ) (hw : ∀ r ∈ w, r ∈ S) :
    ∃ B : List I1RadialWord,
      (∀ W ∈ B, W.letters.length ≤ w.length + 1 ∧ ∀ r ∈ W.letters, r ∈ S) ∧
      ∀ x ∈ Ioo l u, HasDerivAt (i1RadialWordSum S b B)
        (i1RadialWordEval S b ⟨P,n,w⟩ x) x := by
  classical
  induction w generalizing P n with
  | nil =>
    obtain ⟨Q,c,hQ⟩ := exists_i1RadialRationalPrimitive_polynomial S n P
    refine ⟨⟨Q,n,[]⟩ :: i1RadialSimpleWords S c [], ?_, fun x hx => ?_⟩
    · intro W hW
      rcases List.mem_cons.mp hW with rfl | hW
      · simp
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hW
        simpa using hr
    · have hnx (r : ℝ) (hr : r ∈ S) := ne_of_mem_of_not_mem hx (hs r hr)
      have hd := (hQ x (hl.trans_lt hx.1) hnx).add
        (HasDerivAt.fun_sum (u := S) fun j hj =>
          (hasDerivAt_i1RadialHyperlog hb hx [] (a := j) (by
            intro a ha
            rw [List.mem_singleton.mp ha]
            exact hs j hj)).const_mul (c j))
      have he : (fun t => (Q.eval t/(∏ r ∈ S, (t-r)^n r)) +
          ∑ r ∈ S, c r * i1RadialHyperlog b [r] t) =
          i1RadialWordSum S b (⟨Q,n,[]⟩ :: i1RadialSimpleWords S c []) := by
        funext t
        simp only [i1RadialWordSum_cons, i1RadialWordSum_simple, i1RadialWordEval,
          i1RadialHyperlog, mul_one]
      rw [← he]
      refine hd.congr_deriv ?_
      simp only [i1RadialWordEval, i1RadialHyperlog, mul_one, div_eq_mul_inv, sub_add_cancel]
  | cons a w ih =>
    obtain ⟨Q,c,hQ⟩ := exists_i1RadialRationalPrimitive_polynomial S n P
    have ha := hw a (List.mem_cons_self ..)
    have htail : ∀ r ∈ w, r ∈ S := fun r hr => hw r (List.mem_cons_of_mem _ hr)
    let n' (r : ℝ) := n r + (if r = a then 1 else 0)
    obtain ⟨B,hB,hder⟩ := ih n' Q htail
    refine ⟨⟨Q,n,a::w⟩ :: (i1RadialSimpleWords S c (a::w) ++ B.map i1RadialWordNeg),
      ?_, fun x hx => ?_⟩
    · intro W hW
      rcases List.mem_cons.mp hW with rfl | hW
      · exact ⟨Nat.le_succ _, hw⟩
      rcases List.mem_append.mp hW with hp | hb'
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        exact ⟨le_rfl, fun t ht => (List.mem_cons.mp ht).elim
          (fun h => h ▸ (Finset.mem_toList.mp hr)) (hw t)⟩
      · obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hb'
        exact ⟨(hB V hV).1.trans (by simp), (hB V hV).2⟩
    · have hnx (r : ℝ) (hr : r ∈ S) := ne_of_mem_of_not_mem hx (hs r hr)
      have hW := hasDerivAt_i1RadialHyperlog hb hx w (fun r hr => hs r (hw r hr))
      have hsum := HasDerivAt.fun_sum (u := S) fun j hj =>
        (hasDerivAt_i1RadialHyperlog hb hx (a::w) (a := j) (by
          intro r hr
          exact (List.mem_cons.mp hr).elim (fun h => h ▸ hs j hj)
            (fun h => hs r (hw r h)))).const_mul (c j)
      have HD := (((hQ x (hl.trans_lt hx.1) hnx).mul hW).add hsum).sub (hder x hx)
      have he :
          (fun t => (Q.eval t/(∏ r ∈ S, (t-r)^n r)) * i1RadialHyperlog b (a::w) t +
            (∑ r ∈ S, c r * i1RadialHyperlog b (r::a::w) t) - i1RadialWordSum S b B t) =
            i1RadialWordSum S b
              (⟨Q,n,a::w⟩ :: (i1RadialSimpleWords S c (a::w) ++ B.map i1RadialWordNeg)) := by
        funext t
        rw [i1RadialWordSum_cons, i1RadialWordSum_append, i1RadialWordSum_simple,
          i1RadialWordSum_neg]
        simp only [i1RadialWordEval]
        ring
      rw [← he]
      refine HD.congr_deriv ?_
      simp only [i1RadialWordEval, n', i1RadialWordEval_addOrder S ha,
        div_eq_mul_inv]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      ring


/-- Integrate a finite sum of rational words on an interval avoiding every letter. -/
theorem exists_i1RadialWordSumPrimitive (S : Finset ℝ) {l u b : ℝ} (hl : 0 ≤ l)
    (hb : b ∈ Ioo l u) (hs : ∀ r ∈ S, r ∉ Ioo l u) (W : List I1RadialWord) (m : ℕ)
    (hw : ∀ w ∈ W, w.letters.length ≤ m ∧ ∀ r ∈ w.letters, r ∈ S) :
    ∃ B : List I1RadialWord,
      (∀ w ∈ B, w.letters.length ≤ m+1 ∧ ∀ r ∈ w.letters, r ∈ S) ∧
      ∀ x ∈ Ioo l u, HasDerivAt (i1RadialWordSum S b B) (i1RadialWordSum S b W x) x := by
  induction W with
  | nil =>
    refine ⟨[], by simp, fun x _ => ?_⟩
    change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x
    exact hasDerivAt_const x 0
  | cons w W ih =>
    have h := hw w (List.mem_cons_self ..)
    obtain ⟨A,hA,hD⟩ :=
      exists_i1RadialWordPrimitive S hl hb hs w.order w.numerator w.letters h.2
    obtain ⟨B,hB,hE⟩ := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
    refine ⟨A++B, ?_, fun x hx => ?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact ⟨(hA i hi).1.trans (Nat.add_le_add_right h.1 _), (hA i hi).2⟩
      · exact hB i hi
    have H := (hD x hx).add (hE x hx)
    have hfun : (i1RadialWordSum S b A + i1RadialWordSum S b B) =
        i1RadialWordSum S b (A++B) := by
      funext t
      exact (i1RadialWordSum_append S b t A B).symm
    rw [← hfun, i1RadialWordSum_cons]
    exact H

end QED.ThreeLoopE
