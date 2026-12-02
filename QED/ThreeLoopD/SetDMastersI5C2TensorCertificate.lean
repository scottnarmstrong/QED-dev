/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2TensorBase
public import QED.ThreeLoopD.SetDMastersI5C2TensorDiff
import QED.ThreeLoopD.SetDMastersI5C2FinitePart

/-!
# Certification of zero tensor word sums

A tensor expression vanishes if its finite part is zero and
every coefficient in its grouped derivative vanishes.
-/

public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopD.I5C2TensorTerm

theorem eval_eq_zero_of_buckets {s : ℝ} (hs : s ∈ Ioo 0 1) (ρ : ℂ)
    (L : List I5C2TensorTerm) (hL : L.all ready = true)
    (hbase : baseTerms L = [])
    (hderiv : ∀ a ∈ scaleAlphabet, ∀ x ∈ Ioo (0 : ℝ) 1,
      eval ρ x (derivativeBucket L a) = 0) : eval ρ s L = 0 := by
  obtain ⟨P, hp, hP⟩ := exists_polynomial_eval_tensor ρ L hL
  have he : P.eval 0 = (0 : Polynomial ℂ).eval 0 := by simp [hp, hbase, i5C2EvalSum]
  have hQ : Tendsto (fun x : ℝ => (0 : ℂ) - (0 : Polynomial ℂ).eval (log x : ℂ))
      (𝓝[>] 0) (𝓝 0) := by simp
  exact i5C2_eq_of_deriv_eq_of_finitePart (fun x hx =>
    ⟨0, hasDerivAt_eval_zero_of_buckets hx ρ L hL (fun a ha => hderiv a ha x hx),
      hasDerivAt_const x 0⟩) hP hQ he hs

/-- Verify a zero expression by descending through the derivative buckets. -/
@[expose] def zeroCertificate : ℕ → List I5C2TensorTerm → Bool
  | 0, L => L.isEmpty
  | n + 1, L =>
    L.isEmpty || (L.all ready && (baseTerms L).isEmpty &&
      scaleAlphabet.all (fun a => zeroCertificate n (derivativeBucket L a)))

theorem eval_eq_zero_of_certificate {n : ℕ} {L : List I5C2TensorTerm}
    (h : zeroCertificate n L = true) (ρ : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    eval ρ s L = 0 := by
  induction n generalizing L s with
  | zero =>
    have he : L = [] := List.isEmpty_iff.mp h
    subst L
    rfl
  | succ n ih =>
    simp only [zeroCertificate, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with he | ⟨⟨hL, hbase⟩, hderiv⟩
    · have hnil := List.isEmpty_iff.mp he
      subst L
      rfl
    · apply eval_eq_zero_of_buckets hs ρ L hL (List.isEmpty_iff.mp hbase)
      intro a ha x hx
      exact ih (List.all_eq_true.mp hderiv a ha) hx

end QED.ThreeLoopD.I5C2TensorTerm
