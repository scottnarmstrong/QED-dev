/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleImproper
public import QED.ThreeLoopE.SetEMastersI1RadialEndpoint
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Constant term of the physical radial integral

Transport the two finite word primitives to the four endpoints and
combine their Laurent-log expansions. On an integrable slice, the
combined constant term is the exact radial integral.
-/

public section

open MeasureTheory Set Filter Topology Polynomial
open scoped BigOperators

namespace QED.ThreeLoopE

private noncomputable def i1RadialCollectLaurentLog : List (ℤ × ℝ[X]) → (ℤ →₀ ℝ[X])
  | [] => 0
  | p :: P => Finsupp.single p.1 p.2 + i1RadialCollectLaurentLog P

/-- The sum of the coefficients at zero power and zero log degree. -/
@[expose] noncomputable def i1RadialLaurentLogConstant (P : List (ℤ × ℝ[X])) : ℝ :=
  ((P.filter (fun p => p.1 = 0)).map (fun p => p.2.coeff 0)).sum

private theorem i1RadialCollectLaurentLog_eval (P : List (ℤ × ℝ[X])) (t : ℝ) :
    (i1RadialCollectLaurentLog P).sum (fun n p => t^n * p.eval (Real.log t)) =
      i1RadialLaurentLogSum P t := by
  induction P with
  | nil => simp [i1RadialCollectLaurentLog, i1RadialLaurentLogSum]
  | cons p P ih =>
    simp only [i1RadialCollectLaurentLog, i1RadialLaurentLogSum, List.map_cons, List.sum_cons]
    rw [Finsupp.sum_add_index', Finsupp.sum_single_index]
    · exact congrArg (fun x => t^p.1 * p.2.eval (Real.log t) + x) ih
    · simp
    · intro
      simp
    · intro n p q
      simp only [eval_add, mul_add]

private theorem i1RadialCollectLaurentLog_constant (P : List (ℤ × ℝ[X])) :
    (i1RadialCollectLaurentLog P 0).coeff 0 = i1RadialLaurentLogConstant P := by
  induction P with
  | nil => simp [i1RadialCollectLaurentLog, i1RadialLaurentLogConstant]
  | cons p P ih =>
    unfold i1RadialLaurentLogConstant at ih ⊢
    by_cases h : p.1 = 0
    · simp [i1RadialCollectLaurentLog, h, ih]
    · simp [i1RadialCollectLaurentLog, h, ih]

/-- Whenever the function has a limit, any convergent Laurent-log approximation gives it. -/
theorem i1RadialLaurentLogConstant_eq {f : ℝ → ℝ} {a : ℝ} {P : List (ℤ × ℝ[X])}
    (h : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hP : Tendsto (fun t => f t - i1RadialLaurentLogSum P t) (𝓝[>] 0) (𝓝 0)) :
    i1RadialLaurentLogConstant P = a := by
  let Q := i1RadialCollectLaurentLog P
  have H := h.sub hP
  rw [sub_zero] at H
  have H' : Tendsto (fun t : ℝ => ∑ n ∈ Q.support, t^n * (Q n).eval (Real.log t))
      (𝓝[>] 0) (𝓝 a) := H.congr fun t => by
    change f t - (f t - i1RadialLaurentLogSum P t) =
      Q.sum (fun n p => t^n * p.eval (Real.log t))
    rw [i1RadialCollectLaurentLog_eval]
    ring
  have he := i1RadialLaurentLog_limit Q.support Q a H'
  rw [← i1RadialCollectLaurentLog_constant]
  by_cases h0 : 0 ∈ Q.support
  · rw [show i1RadialCollectLaurentLog P 0 = C a from he.2.1 h0, coeff_C_zero]
  · have H0 : Q 0 = 0 := Finsupp.notMem_support_iff.mp h0
    change (Q 0).coeff 0 = a
    rw [H0, he.2.2 h0, coeff_zero]

private theorem i1ScaleEndpoint_expansion (S : Finset ℝ) {t : ℝ} (ht : 0 < t)
    (hS : ∀ s : ℝ, 0 < s → s ≠ t → s ∉ S) (A B : List I1RadialWord)
    (hA : ∀ a ∈ A, ∀ r ∈ a.letters, r ∈ S) (hB : ∀ b ∈ B, ∀ r ∈ b.letters, r ∈ S) :
    let P := i1RadialWordSum S (t/2) A
    let Q := i1RadialWordSum S (t+1) B
    i1RadialEndpointExpansion (fun ε : ℝ => (P (t-ε)-P ε) + (Q ε⁻¹-Q (t+ε))) := by
  have hL : ∀ r ∈ S, r ∉ Ioo (0 : ℝ) t := fun r hr hm => hS r hm.1 hm.2.ne hr
  have hb : t/2 ∈ Ioo (0 : ℝ) t := ⟨by linarith, by linarith⟩
  have h₀ := i1RadialEndpointExpansion.affine_words S A (e := 0) (c := 1) one_ne_zero hb
    (fun s hs => by simpa using hs) hL hA
  simp only [one_mul, zero_add] at h₀
  have h₁ := i1RadialEndpointExpansion.affine_words S A (e := t) (c := -1) (by norm_num) hb
    (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩) hL hA
  have hb' : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hR : ∀ r ∈ S, r ∉ Ioo t (t+2) :=
    fun r hr hm => hS r (ht.trans hm.1) (ne_of_gt hm.1) hr
  have h₂ := i1RadialEndpointExpansion.affine_words S B (e := t) (c := 1) one_ne_zero hb'
    (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) hR hB
  simp only [one_mul] at h₂
  have hi : (t+1)⁻¹ ∈ Ioo (0 : ℝ) t⁻¹ := by
    constructor
    · positivity
    · exact (inv_lt_inv₀ (by linarith : 0 < t+1) ht).2 (by linarith)
  have h₃ := i1RadialEndpointExpansion.inverse_words S B hi
    (fun r hr hm => by
      simp only [inv_inv, mem_Ioi] at hm
      exact hS r (ht.trans hm) (ne_of_gt hm) hr) hB
  simp only [inv_inv] at h₃
  have h₁' : i1RadialEndpointExpansion (fun ε => i1RadialWordSum S (t/2) A (t-ε)) := by
    convert h₁ using 2
    ring_nf
  apply ((h₁'.add (h₀.const_mul (-1))).add (h₃.add (h₂.const_mul (-1)))).congr
  exact Eventually.of_forall fun ε => by ring

/-- A Laurent-log constant term of explicit endpoint primitives gives almost every radial slice. -/
theorem ae_i1RadialSlice_eq_constantTerm :
    ∀ᵐ w ∂volume.restrict i1RadialShapeBox,
      let S := i1ScaleRootSet (w 0) (w 1) (w 2)
      ∃ (t : ℝ) (A B : List I1RadialWord) (C : List (ℤ × ℝ[X])), 0 < t ∧
        (∀ s : ℝ, 0 < s → s ≠ t → s ∉ S) ∧
        (∀ a ∈ A, a.letters.length ≤ 3 ∧ ∀ r ∈ a.letters, r ∈ S) ∧
        (∀ b ∈ B, b.letters.length ≤ 3 ∧ ∀ r ∈ b.letters, r ∈ S) ∧
        (let P := i1RadialWordSum S (t/2) A
         let Q := i1RadialWordSum S (t+1) B
         Tendsto (fun ε : ℝ =>
           (P (t-ε)-P ε) + (Q ε⁻¹-Q (t+ε)) - i1RadialLaurentLogSum C ε)
           (𝓝[>] 0) (𝓝 0)) ∧
        i1RadialLaurentLogConstant C =
          ∫ s in Ioi (0 : ℝ), i1SquareRadialDensity (Fin.cons s w) := by
  filter_upwards [ae_i1RadialSlice_eq_wordLimits] with w hw
  obtain ⟨t,A,B,ht,hS,hA,hB,h⟩ := hw
  obtain ⟨C,hC⟩ := i1ScaleEndpoint_expansion (i1ScaleRootSet (w 0) (w 1) (w 2)) ht hS A B
    (fun a ha => (hA a ha).2) (fun b hb => (hB b hb).2)
  exact ⟨t,A,B,C,ht,hS,hA,hB,hC,i1RadialLaurentLogConstant_eq h hC⟩

end QED.ThreeLoopE
