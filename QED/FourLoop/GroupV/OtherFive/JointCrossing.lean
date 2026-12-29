/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointJump
public import QED.FourLoop.Passage.PathRowsJoint
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The crossing at one with a single adjoint direction

The two expansions can be taken from the usual leg data. The checks
in the middle can use two vectors of polynomials directly, without
requiring the full matrix. The scalar error has a separate budget.
-/

open Finset Filter Topology Matrix Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Cut

variable {n : ℕ} {G : ℝ → Fin n → ℝ} {r r' : RowFunctions (n := n)} {l : ℕ} {δ μ : ℚ}

/-- A rational vector read as a real function along the path. -/
noncomputable def vector (u : Fin n → ℚ[X]) (x : ℝ) (i : Fin n) : ℝ :=
  aeval x (u i)

/-- A polynomial vector is analytic at the crossing. -/
theorem analytic_vector (u : Fin n → ℚ[X]) : AnalyticAt ℝ (vector u) 1 :=
  analyticAt_pi_iff.2 fun i => (analyticAt_id (𝕜 := ℝ)).aeval_polynomial (u i)

/-- Check the finite parts against this pair of vectors. Lower-order
remainders require Taylor bounds, only at the places with a nonzero entry. -/
structure Certificate (r r' : RowFunctions (n := n)) (l : ℕ)
    (G : ℝ → Fin n → ℝ) (δ : ℚ) where
  K : ℕ
  left : SingularTermsAtOne r l K
  right : SingularTermsAtOne r' 0 K
  u : Fin n → ℚ[X]
  b : Fin n → ℚ[X]
  d : Fin n → ℕ → ℚ
  w : Fin n → ℚ[X]
  eq : ∀ i, ∑ j : Fin r.N, left.finitePart j * r.S j i - ∑ j : Fin r'.N,
      right.finitePart j * r'.S j i =
    (X - 1) * (derivative (u i) + b i) - (K : ℚ[X]) * u i +
      (∑ k ∈ range (K + 1), C (d i k) * (X - 1) ^ k + (X - 1) ^ (K + 1) * w i)
  β : Fin n → ℕ → ℚ
  bound : ∀ i, ∀ k ≤ K, d i k ≠ 0 → |tcoef 1 (K - k) fun x => G x i| ≤ β i k
  err : ∑ i, ∑ k ∈ range (K + 1), |d i k| * β i k ≤ δ

/-- Existing checked polynomial identities can still be used when only
their single contracted equation is proved. -/
noncomputable def ofJoint {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]}
    (J : JointAtOneData e m r r' l G δ) : Certificate r r' l G δ where
  K := J.K
  left := J.left
  right := J.right
  u i := J.y i * (e i).map (Int.castRingHom ℚ)
  b i := ∑ j, J.y j * (m j i).map (Int.castRingHom ℚ)
  d := J.d
  w := J.w
  eq := J.eq
  β := J.β
  bound := J.bound
  err := J.err

/-- The crossing pays for the finite-part tests and just one coefficient of the defect. -/
theorem Certificate.join (J : Certificate r r' l G δ) (hG : AnalyticAt ℝ G 1)
    (h : |loss 1 J.K G (vector J.u) (vector J.b)| ≤ μ) : JointAtOne r r' l G (μ + δ) := by
  intro L L' hL hL'
  have pos {r : RowFunctions (n := n)} {k : ℕ} (a : SingularTermsAtOne r k J.K) :
      (0 : ℝ) < a.R / a.Q := by
    obtain ⟨-, b2, -⟩ := Stored.centred_sound a.centred
    exact div_pos (by exact_mod_cast b2) (by exact_mod_cast a.hQ)
  have key := jump (p := 1) (K := J.K) hG (Q := J.left.pathTerm) (Q' := J.right.pathTerm)
    (pos J.left) (pos J.right)
    (f := SingularTermsAtOne.pathRow r l) (f' := SingularTermsAtOne.pathRow r' 0)
    (J.left.tendsto_pathRow_sub.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx))
    (J.right.tendsto_pathRow_sub.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx))
    (.of_forall fun x => (sub_add_cancel _ _).symm) (.of_forall fun x => (sub_add_cancel _ _).symm)
    J.left.analyticAt_pathTerm J.right.analyticAt_pathTerm
    (fun t => (polesOk_sound J.left.poles t).1) (fun t => (polesOk_sound J.right.poles t).1)
    (fun t => (polesOk_sound J.left.poles t).2) (fun t => (polesOk_sound J.right.poles t).2)
    (analytic_vector J.u) (analytic_vector J.b) (w := fun x i => ∑ k ∈ range (J.K + 1),
      (J.d i k : ℝ) * (x - 1) ^ k + (x - 1) ^ (J.K + 1) * aeval x (J.w i))
    (analyticAt_pi_iff.2 fun i => (Finset.analyticAt_fun_sum _ fun k _ => by fun_prop).fun_add
      (by have := (analyticAt_id (𝕜 := ℝ) (z := (1 : ℝ))).aeval_polynomial (J.w i); fun_prop))
    (.of_forall fun x i => by
      have h1 := congrArg (aeval x) (J.eq i)
      have h2 : deriv (fun t : ℝ => vector J.u t i) x =
          aeval x (derivative (J.u i)) := (Polynomial.hasDerivAt_aeval (J.u i) x).deriv
      rw [J.left.finPart_eq, J.right.finPart_eq, ← map_sub, h1, adj, h2]
      simp only [vector, map_add, map_sub, map_mul, map_pow, map_sum, map_natCast,
        aeval_X, map_one, aeval_C, eq_ratCast])
    (L := L) (L' := L') (by simpa only [SingularTermsAtOne.pathRow_dot] using hL)
    (by simpa only [SingularTermsAtOne.pathRow_dot] using hL')
  rw [Rat.cast_add, key, tcoef_remainder_dot hG (r := fun i k => (J.d i k : ℝ))
    (w := fun x i => aeval x (J.w i))
    (analyticAt_pi_iff.2 fun i => (analyticAt_id (𝕜 := ℝ)).aeval_polynomial (J.w i))]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  refine le_trans ?_ ((Rat.cast_le (K := ℝ)).2 J.err)
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul]
  push_cast
  by_cases h : J.d i k = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (J.bound i k (Nat.lt_succ_iff.1 (mem_range.1 hk)) h)
      (abs_nonneg _)

/-- In the exact case the bound is just the cost of the finite-part identity. -/
theorem Certificate.join_of_action (J : Certificate r r' l G δ) (hG : AnalyticAt ℝ G 1)
    (h : ∃ᶠ x in 𝓝[≠] (1 : ℝ), Action G x (vector J.u x) (vector J.b x) 0) :
    JointAtOne r r' l G δ := by
  have h0 := loss_of_action (K := J.K) hG (analytic_vector J.u) (analytic_vector J.b) h
  simpa only [zero_add] using J.join (μ := 0) hG (by rw [h0, abs_zero, Rat.cast_zero])

/-- Use the result directly in a `Flow.jump` with the two original scalar rows. -/
theorem limits (h : JointAtOne r r' l G δ) {L L' : ℝ}
    (hl : Tendsto (pairing (SingularTermsAtOne.pathRow r l) G) (𝓝[<] 1) (𝓝 L))
    (hr : Tendsto (pairing (SingularTermsAtOne.pathRow r' 0) G) (𝓝[>] 1) (𝓝 L')) :
    |L - L'| ≤ δ := by
  have he (r : RowFunctions (n := n)) (l : ℕ) :
      pairing (SingularTermsAtOne.pathRow r l) G =
        fun x => (r.D.row r.N).lam l x ⬝ᵥ r.ordValueAt G x :=
    funext fun x => SingularTermsAtOne.pathRow_dot r l G x
  exact h L L' (he r l ▸ hl) (he r' 0 ▸ hr)

end QED.FourLoop.GroupV.OtherFive.Cut
