/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Set (e), master I₄: Chen transport of normalized words

The alternating sum over cuts of an iterated word is independent of
the point where two solutions of the same kernel equations are compared.
Starting the second solution at the right endpoint computes the
logarithmic expansion of the first solution there.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Chen transport sum with the reversed prefix already accumulated in `u`. -/
noncomputable def i4OuterWordTransport (F G : List α → ℝ → ℝ)
    (u : List α) : List α → ℝ → ℝ
  | [] => fun x => G u x * F [] x
  | a :: w => fun x => G u x * F (a :: w) x - i4OuterWordTransport F G (a :: u) w x

theorem i4_outer_word_transport_hasDerivAt
    {K : α → ℝ} {F G : List α → ℝ → ℝ} {x : ℝ}
    (hF0 : HasDerivAt (F []) 0 x)
    (hF : ∀ a w, HasDerivAt (F (a :: w)) (K a * F w x) x)
    (hG : ∀ a w, HasDerivAt (G (a :: w)) (K a * G w x) x)
    {d : ℝ} {u : List α} (hu : HasDerivAt (G u) d x) (w : List α) :
    HasDerivAt (i4OuterWordTransport F G u w) (d * F w x) x := by
  induction w generalizing d u with
  | nil =>
    exact (hu.mul hF0).congr_deriv (by rw [mul_zero, add_zero])
  | cons a w ih =>
    refine (((hu.mul (hF a w)).sub (ih (hG a u))).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)

theorem i4_outer_word_transport_eq {K : α → ℝ → ℝ} {F G : List α → ℝ → ℝ}
    {a b s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hF0 : ∀ x ∈ Ioo a b, HasDerivAt (F []) 0 x)
    (hG0 : ∀ x ∈ Ioo a b, HasDerivAt (G []) 0 x)
    (hF : ∀ x ∈ Ioo a b, ∀ e w, HasDerivAt (F (e :: w)) (K e x * F w x) x)
    (hG : ∀ x ∈ Ioo a b, ∀ e w, HasDerivAt (G (e :: w)) (K e x * G w x) x)
    (w : List α) :
    i4OuterWordTransport F G [] w s = i4OuterWordTransport F G [] w t := by
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (i4OuterWordTransport F G [] w) 0 x := by
    simpa only [zero_mul] using
    (i4_outer_word_transport_hasDerivAt (hF0 x hx) (hF x hx) (hG x hx) (hG0 x hx) w)
  exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hs ht

private theorem i4_outer_transport_nonempty_expansion {F G : List α → ℝ → ℝ}
    (hG : ∀ u : List α, u ≠ [] → ∃ Q : Polynomial ℝ,
      Q.coeff 0 = 0 ∧ I4OuterLogExpansion (𝓝[>] 0) (G u) Q)
    (v : List α) (hF : ∀ w : List α, w.length ≤ v.length →
      ∃ P : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) (F w) P)
    (u : List α) (hu : u ≠ []) :
    ∃ R : Polynomial ℝ, R.coeff 0 = 0 ∧
      I4OuterLogExpansion (𝓝[>] 0) (i4OuterWordTransport F G u v) R := by
  induction v generalizing u with
  | nil =>
    obtain ⟨Q, hQ, hGQ⟩ := hG u hu
    obtain ⟨P, hP⟩ := hF [] le_rfl
    exact ⟨Q * P, by rw [mul_coeff_zero, hQ, zero_mul], i4_outer_log_expansion_mul hGQ hP⟩
  | cons a v ih =>
    obtain ⟨Q, hQ, hGQ⟩ := hG u hu
    obtain ⟨P, hP⟩ := hF (a :: v) le_rfl
    obtain ⟨R, hR, hT⟩ := ih (fun w hw => hF w (by simpa using Nat.le_succ_of_le hw))
      (a :: u) (List.cons_ne_nil _ _)
    exact ⟨Q * P - R, by simp only [coeff_sub, mul_coeff_zero, hQ, hR, zero_mul, sub_zero],
      i4_outer_log_expansion_sub (i4_outer_log_expansion_mul hGQ hP) hT⟩

theorem i4_outer_transport_right_expansion {F G : List α → ℝ → ℝ}
    (hG0 : ∀ x, G [] x = 1)
    (hG : ∀ u : List α, u ≠ [] → ∃ Q : Polynomial ℝ,
      Q.coeff 0 = 0 ∧ I4OuterLogExpansion (𝓝[>] 0) (G u) Q)
    (c : List α → ℝ)
    (hC : ∀ w, I4OuterLogExpansion (𝓝[>] 0) (i4OuterWordTransport F G [] w) (C (c w)))
    (w : List α) :
    ∃ P : Polynomial ℝ, P.coeff 0 = c w ∧ I4OuterLogExpansion (𝓝[>] 0) (F w) P := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil =>
      refine ⟨C (c []), coeff_C_zero, i4_outer_log_expansion_congr (hC []) ?_⟩
      exact Eventually.of_forall fun x => by simp [i4OuterWordTransport, hG0]
    | cons a w =>
      have hF (v : List α) (hv : v.length ≤ w.length) :
          ∃ P : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) (F v) P := by
        obtain ⟨P, _, hP⟩ := ih v.length (by simp only [List.length_cons] at h; omega) v rfl
        exact ⟨P, hP⟩
      obtain ⟨Q, hQ, hT⟩ := i4_outer_transport_nonempty_expansion hG w hF [a] (by simp)
      refine ⟨C (c (a :: w)) + Q, by simp [coeff_add, hQ], ?_⟩
      refine i4_outer_log_expansion_congr (i4_outer_log_expansion_add (hC (a :: w)) hT)
        (Eventually.of_forall fun x => ?_)
      simp [i4OuterWordTransport, hG0]

end QED.ThreeLoopE

end
