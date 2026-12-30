/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FeedDirectChange
public import QED.FourLoop.GroupV.Rows.DerivativeRows

/-! # Endpoint Euler derivatives in the explicit column system -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Finset Filter Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows
open QED.FourLoop.Ends (theta)

/-- The derivative steps express each listed Euler derivative in the changed functions. -/
theorem direct_derivative {N n : ℕ} {S : List Col} {l : MatrixRows} {A : DerivativeRows}
    {g : ℕ → List (ℕ × MatrixEntry)} {G : ℝ → Fin n → ℝ} {F : Filter ℝ}
    (hl : (List.range N).map g = l) (hN : systemTest S N = true)
    (hn : A.numbersTest n = true) (hb : A.basesTest g N = true)
    (hg : ∀ a < A.groups.length, (A.group a).test S N = true)
    (hF : IsGoodEnd F) (hG : AnalyticOnNhd ℝ G (Set.Ioi 0))
    (hH : Solution (fun j : Fin N => evp (eqLead S j)) (fun j k => evp (eqCoef S j k))
      (changedValue l G)) :
    ∀ (k t : ℕ) (ht : t < A.n), A.order t = k →
      IsCombination F (changedValue (N := N) l G)
        (theta^[k] (fun x => G x ⟨A.index t, DerivativeRows.index_lt hn ht⟩)) (A.row t) := by
  intro k
  induction k with
  | zero =>
    intro t ht hk
    have h1 := List.all_eq_true.1 hb t (List.mem_range.2 ht)
    rw [hk, Nat.beq_refl, Bool.not_true, Bool.false_or] at h1
    have hbase := baseTest_sound (i := ⟨A.index t, DerivativeRows.index_lt hn ht⟩) hl h1
    refine .of_forall fun x => ?_
    have hv (j : Fin N) :
        changedValue l G x j = ∑ i, aeval x (storedMatrix N n l j i) * G x i := rfl
    simp only [hv, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, hbase, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rfl
  | succ k ih =>
    intro t ht hk
    have h1 := ((Bool.and_eq_true _ _).mp (List.all_eq_true.1 hn t (List.mem_range.2 ht))).2
    rw [hk] at h1
    change (false || _) = true at h1
    rw [Bool.false_or] at h1
    obtain ⟨h23, h4⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h23
    have h2 := Nat.blt_eq.mp h2
    have h3 := Nat.blt_eq.mp h3
    generalize (A.tag.get t).2.2.1 = a at h2 h3 h4
    generalize (A.tag.get t).2.2.2 = q at h3 h4
    have hs := StepGroup.test_sound hN (hg a h2) h3
    generalize stepAt (A.group a).steps q = s at h4 hs
    simp only [DerivativeRows.endsAt, Bool.and_eq_true] at h4
    obtain ⟨h5, h6, h7, h8⟩ := h4
    have h5 := Nat.eq_of_beq_eq_true h5
    have h6 := Nat.eq_of_beq_eq_true h6
    have h7 := Nat.eq_of_beq_eq_true h7
    have h8 := Nat.blt_eq.mp h8
    have hi := ih s.a h8 (by omega)
    have hi' : (⟨A.index s.a, DerivativeRows.index_lt hn h8⟩ : Fin n) =
        ⟨A.index t, DerivativeRows.index_lt hn ht⟩ := Fin.ext h6
    rw [hi'] at hi
    change StepIdentities _ _ (A.row s.a) (A.row s.b) _ _ _ at hs
    rw [h5] at hs
    rw [Function.iterate_succ_apply']
    refine hi.step hF (fun x hx j => (analyticAt_pi_iff.mp (hH.smooth x hx) j).differentiableAt)
      (fun x hx j => ?_) (fun x hx => ?_) ⟨_, _, _, hs.ne, hs.neg, hs.lead, hs.hcof, hs.row⟩
    · have hj := (hasDerivAt_pi.mp ((hH.smooth x hx).differentiableAt.hasDerivAt) j).deriv
      rw [hj]
      exact hH.eqn x hx j
    · have ha : AnalyticOnNhd ℝ (fun x => G x ⟨A.index t, DerivativeRows.index_lt hn ht⟩)
        (Set.Ioi 0) :=
        fun x hx => analyticAt_pi_iff.mp (hG x hx) _
      exact (analyticOn_theta_iterate ha k x hx).differentiableAt

end QED.FourLoop.GroupV.LegsGraded.Feed478
