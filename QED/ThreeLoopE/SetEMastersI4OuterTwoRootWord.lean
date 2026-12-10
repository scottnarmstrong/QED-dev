/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterEscapingEndpoint
public import QED.ThreeLoopE.SetEMastersI4OuterRayWord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Set (e), master I₄: the surviving words of a two-root limit

If an affine root escapes, any word containing that root dies in the
two-root limit. The surviving words are ordinary harmonic
polylogarithms, with a sign for every terminating-root letter.
-/

@[expose] public section

open Real QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

theorem i4_outer_two_root_word_eq_zero_of_mem {a b d : α} (ha : d ≠ a) (hb : d ≠ b)
    {w : List α} (hw : d ∈ w) (x : ℝ) :
    i4OuterWord (i4OuterTwoRootKernel a b) a w x = 0 := by
  induction w generalizing x with
  | nil => simp at hw
  | cons e w ih =>
    have hn : ¬ I4OuterWordZeros a (e :: w) := fun h => ha (h d hw)
    rw [i4OuterWord, ite_eq_right hn]
    rw [List.mem_cons] at hw
    obtain rfl | hw := hw
    · simp [i4OuterTwoRootKernel, ha, hb]
    · simp [ih hw]

private theorem i4_two_root_transport_eq_zero {a b d : α} (ha : d ≠ a) (hb : d ≠ b)
    {v w : List α} (hd : d ∈ v ∨ d ∈ w) (x : ℝ) :
    i4OuterWordTransport (i4OuterWord (i4OuterTwoRootKernel a b) a)
      (fun u x => i4OuterWord (i4OuterTwoRootKernel b a) b u (1 - x)) v w x = 0 := by
  induction w generalizing v with
  | nil =>
    have hv := hd.resolve_right List.not_mem_nil
    simp [i4OuterWordTransport, i4_outer_two_root_word_eq_zero_of_mem hb ha hv]
  | cons e w ih =>
    rw [i4OuterWordTransport]
    have hd' : d ∈ e :: v ∨ d ∈ w := by
      simpa only [List.mem_cons, or_assoc, or_left_comm] using hd
    dsimp only
    rw [ih hd', sub_zero]
    obtain hv | hw := hd
    · simp [i4_outer_two_root_word_eq_zero_of_mem hb ha hv]
    · simp [i4_outer_two_root_word_eq_zero_of_mem ha hb hw]

theorem i4_outer_two_root_endpoint_eq_zero_of_mem {a b d : α} (ha : d ≠ a) (hb : d ≠ b)
    {w : List α} (hw : d ∈ w) : i4OuterTwoRootEndpoint a b w = 0 :=
  i4_two_root_transport_eq_zero ha hb (Or.inr hw) (1 / 2)

/-- Relabel the two surviving roots as harmonic letters. -/
def i4OuterBinaryLabel (a e : α) : Letter := if e = a then .zero else .one

/-- Sign from the reciprocal kernel of the terminating root. -/
def i4OuterBinarySign (a e : α) : ℝ := if e = a then 1 else -1

/-- Sign of a harmonic word in the increasing reciprocal convention. -/
def i4OuterBinaryWordSign (a : α) (w : List α) : ℝ :=
  (w.map (i4OuterBinarySign a)).prod

private theorem i4_binary_label_word_zeros (a : α) (w : List α) :
    AllZero (w.map (i4OuterBinaryLabel a)) ↔ I4OuterWordZeros a w := by
  induction w with
  | nil => simp
  | cons e w ih =>
    by_cases h : e = a <;>
      simp [i4OuterBinaryLabel, h, ih]

private theorem i4_binary_zeros_sign {a : α} {w : List α} (hw : I4OuterWordZeros a w) :
    i4OuterBinaryWordSign a w = 1 := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨rfl, h⟩ := i4_outer_word_zeros_cons.mp hw
    change i4OuterBinarySign e e * i4OuterBinaryWordSign e w = 1
    simp [i4OuterBinarySign, ih h]

private theorem i4_two_root_kernel_label {a b e : α} (hab : a ≠ b) (he : e = a ∨ e = b)
    (x : ℝ) :
    i4OuterTwoRootKernel a b e x =
      i4OuterBinarySign a e * Letter.kernel (i4OuterBinaryLabel a e) x := by
  obtain rfl | rfl := he
  · simp [i4OuterTwoRootKernel, i4OuterBinarySign, i4OuterBinaryLabel, Letter.kernel]
  · simp only [i4OuterTwoRootKernel, i4OuterBinarySign, i4OuterBinaryLabel,
      ite_eq_right hab.symm, ite_true, Letter.kernel, neg_one_mul]
    rw [← neg_sub 1 x, inv_neg]

theorem i4_outer_two_root_word_eq_hpl {a b : α} (hab : a ≠ b)
    {w : List α} (hw : ∀ e ∈ w, e = a ∨ e = b) (x : ℝ) :
    i4OuterWord (i4OuterTwoRootKernel a b) a w x =
      i4OuterBinaryWordSign a w * hpl (w.map (i4OuterBinaryLabel a)) x := by
  induction w generalizing x with
  | nil => simp [i4OuterWord, i4OuterBinaryWordSign]
  | cons e w ih =>
    have htail : ∀ d ∈ w, d = a ∨ d = b := fun d hd => hw d (List.mem_cons_of_mem _ hd)
    by_cases h0 : I4OuterWordZeros a (e :: w)
    · rw [i4_outer_word_of_zeros h0, i4_binary_zeros_sign h0,
        hpl_of_allZero ((i4_binary_label_word_zeros _ _).2 h0), List.length_map, one_mul]
    · have h₀ : ¬ AllZero (i4OuterBinaryLabel a e :: w.map (i4OuterBinaryLabel a)) :=
        fun h => h0 ((i4_binary_label_word_zeros _ _).1 h)
      rw [i4OuterWord, ite_eq_right h0, List.map_cons, hpl_cons_of_not_allZero h₀]
      simp_rw [i4_two_root_kernel_label hab (hw e (by simp)), ih htail]
      simp only [i4OuterBinaryWordSign, List.map_cons, List.prod_cons]
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext t
      ring

end QED.ThreeLoopE

end
