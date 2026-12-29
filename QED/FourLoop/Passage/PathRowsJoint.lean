/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.PathRows
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The joint at `t = 1` of two rows with different functions

Both rows are written for the functions of the path. Their finite parts at `t = 1` differ by the
adjoint operator of the equations, up to a remainder that costs bounds of Taylor coefficients.
-/

open Finset Filter Topology Matrix
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.Passage

section JointOne

open Polynomial
open QED.FourLoop.Passage.Packed (Head terms rowQ)

variable {n : ℕ}

/-- The singular terms of the leg `k` of a row at `t = 1`: the stored tests of `tendsto_rest`. The
table `T` has the rows of the terms from the row `1` on. -/
structure SingularTermsAtOne (r : RowFunctions (n := n)) (k K : ℕ) where
  T : Leg.Tab
  Q : ℕ
  R : ℕ
  n' : ℕ
  d : ℕ
  m₁ : ℕ
  m₂ : ℕ
  hk : k < r.D.K
  hQ : 0 < Q
  hn : 0 < n'
  sum : withCols 1 r.D.cs (fun S => sumTest S m₁ m₂) = true
  centred : Stored.centred Q Q R (r.D.leg k) = true
  fin : Stored.FinChecks r.N r.D.cs (r.D.leg k)
  poles : polesOk K (heads (r.D.leg k)) = true
  heads : headTests r.N r.D.sys m₁ T n' (r.D.leg k) 1 = true

namespace SingularTermsAtOne

variable {r : RowFunctions (n := n)} {k K : ℕ} (a : SingularTermsAtOne r k K)

/-- The part of the row `j` without logarithm and root, times `(t - 1) ^ K`: a polynomial in `t`.
-/
noncomputable def finitePart (j : ℕ) : ℚ[X] := C (1 / ((a.n' : ℚ) * (a.Q : ℚ) ^ (K + a.d + 1))) *
  ((headPol a.T a.Q a.d K j (Leg.heads (r.D.leg k)) 1).map (Int.castRingHom ℚ)).comp
    (C (a.Q : ℚ) * X - C (a.Q : ℚ))

/-- The terms for the functions of the path. -/
noncomputable def pathTerm (t : Fin (Leg.heads (r.D.leg k)).length) : Term (Fin n) where
  s := (Leg.heads (r.D.leg k))[t].s
  b := (Leg.heads (r.D.leg k))[t].t
  a := (Leg.heads (r.D.leg k))[t].k
  q x i := ∑ s : Ord fun _ : Fin r.N => 0,
    (terms a.T a.Q a.Q a.n' 1 (Leg.heads (r.D.leg k)) t).q x s * r.changeMatrix x s.1 i

/-- The row for the functions of the path. -/
noncomputable def pathRow (r : RowFunctions (n := n)) (k : ℕ) (x : ℝ) (i : Fin n) : ℝ :=
  ∑ s : Ord fun _ : Fin r.N => 0, (r.D.row r.N).lam k x s * r.changeMatrix x s.1 i

/-- The row for the functions of the path has the same product as the row for its own functions. -/
theorem pathRow_dot (r : RowFunctions (n := n)) (k : ℕ) (G : ℝ → Fin n → ℝ) (x : ℝ) :
    pathRow r k x ⬝ᵥ G x = (r.D.row r.N).lam k x ⬝ᵥ r.ordValueAt G x := by
  simp only [dotProduct, pathRow, RowFunctions.ordValueAt, RowFunctions.valueAt, mulVec, sum_mul,
      mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by ring

/-- The entries of the matrix of the change are analytic. -/
theorem analyticAt_changeMatrix (r : RowFunctions (n := n)) (i : Fin r.N) (j : Fin n) (p : ℝ) :
    AnalyticAt ℝ (fun x => r.changeMatrix x i j) p :=
  (analyticAt_id (𝕜 := ℝ) (z := p)).aeval_polynomial (r.S i j)

/-- The coefficients of the singular terms are analytic at `t = 1`. -/
theorem analyticAt_pathTerm (t) : AnalyticAt ℝ (a.pathTerm t).q 1 :=
  analyticAt_pi_iff.2 fun _ => Finset.analyticAt_fun_sum _ fun s _ =>
    (analyticAt_pi_iff.1 (Packed.analyticAt_terms _ _ _) s).mul (analyticAt_changeMatrix r _ _ _)

/-- The row minus its singular terms tends to zero. -/
theorem tendsto_pathRow_sub : Tendsto (fun x => pathRow r k x - ∑ t,
    (a.pathTerm t).val (a.R / a.Q) 1 x) (𝓝[≠] 1)
    (𝓝 0) := by
  have hQ' : (a.Q : ℝ) ≠ 0 := by exact_mod_cast a.hQ.ne'
  obtain ⟨-, -, b3⟩ := Stored.centred_sound a.centred
  have h1 := a.sum
  rw [withCols_eq] at h1
  have h2 := tendsto_rest (o := fun _ : Fin r.N => 0) h1 a.hn
    (fun B hB => ⟨(a.fin.sound B hB).1, b3 B hB⟩) a.heads
  rw [div_self hQ'] at h2
  refine tendsto_pi_nhds.2 fun i => ?_
  have h3 := tendsto_finsetSum Finset.univ fun (s : Ord fun _ : Fin r.N => 0) (_ : s ∈ univ) =>
    (tendsto_pi_nhds.1 h2 s).mul ((analyticAt_changeMatrix r s.1 i 1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {1}ᶜ)))
  simp only [Pi.zero_apply, zero_mul, sum_const_zero] at h3
  refine h3.congr fun x => ?_
  rw [Pi.sub_apply, Finset.sum_apply, pathRow]
  simp only [Pi.sub_apply, Finset.sum_apply, sub_mul, sum_sub_distrib]
  congr 1
  · rw [Stored.lam_fin a.hk]; rfl
  · simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp only [Term.val, pathTerm, sum_div, mul_sum]
    exact sum_congr rfl fun s _ => by
      change weight (a.R / a.Q) 1 (Leg.heads (r.D.leg k))[t].s (Leg.heads (r.D.leg k))[t].t x *
        ((terms a.T a.Q a.Q a.n' 1 (Leg.heads (r.D.leg k)) t).q x s /
          (x - 1) ^ (Leg.heads (r.D.leg k))[t].k) * r.changeMatrix x s.1 i =
        weight (a.R / a.Q) 1 (Leg.heads (r.D.leg k))[t].s (Leg.heads (r.D.leg k))[t].t x *
        ((terms a.T a.Q a.Q a.n' 1 (Leg.heads (r.D.leg k)) t).q x s * r.changeMatrix x s.1 i /
          (x - 1) ^ (Leg.heads (r.D.leg k))[t].k)
      ring

/-- The finite part, from the stored tables. -/
theorem finPart_eq (x : ℝ) (i : Fin n) : finPart a.pathTerm 1 K x i =
    aeval x (∑ j : Fin r.N, a.finitePart j * r.S j i) := by
  have hQ' : (a.Q : ℝ) ≠ 0 := by exact_mod_cast a.hQ.ne'
  have h1 (s : Ord fun _ : Fin r.N => 0) : aeval x (a.finitePart s.1) =
      finPart (terms a.T a.Q a.Q a.n' 1 (Leg.heads (r.D.leg k))) 1 K x s := by
    have h2 := finPart_terms (T := a.T) (C₀ := a.Q) (n := a.n') (d := a.d) a.hQ
      (Leg.heads (r.D.leg k)) 1 a.poles x s
    rw [div_self hQ'] at h2
    rw [h2, finitePart, map_mul, aeval_C, aeval_comp]
    simp only [map_sub, map_mul, aeval_X, eq_ratCast, map_natCast]
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
    push_cast
    ring
  rw [map_sum]
  have h3 : ∑ j : Fin r.N, aeval x (a.finitePart j * r.S j i) = ∑ s : Ord fun _ : Fin r.N => 0,
      aeval x (a.finitePart s.1 * r.S s.1 i) := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => (Fin.sum_univ_one fun _ =>
        aeval x (a.finitePart j * r.S j i)).symm
  rw [h3]
  simp only [map_mul, h1, finPart, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  change (if (Leg.heads (r.D.leg k))[t].s = 0 ∧ (Leg.heads (r.D.leg k))[t].t = 0 then
    (x - 1) ^ (K - (Leg.heads (r.D.leg k))[t].k) * ∑ s : Ord fun _ : Fin r.N => 0, _ else 0) = _
  by_cases h : (Leg.heads (r.D.leg k))[t].s = 0 ∧ (Leg.heads (r.D.leg k))[t].t = 0
  · rw [ite_eq_left h, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have h4 : ((terms a.T a.Q a.Q a.n' 1 (Leg.heads (r.D.leg k)) t : Term (Ord fun _ :
      Fin r.N => 0)).s = 0 ∧ (terms a.T a.Q a.Q a.n' 1 (Leg.heads (r.D.leg k)) t : Term (Ord fun _ :
      Fin r.N => 0)).b = 0) := h
    rw [ite_eq_left h4]
    change _ = _ * _ * r.changeMatrix x s.1 i
    exact (mul_assoc _ _ _).symm
  · rw [ite_eq_right h]
    refine (sum_eq_zero fun s _ => ?_).symm
    rw [ite_eq_right (show ¬((terms a.T a.Q a.Q a.n' 1 (Leg.heads (r.D.leg k)) t : Term (Ord fun _ :
      Fin r.N => 0)).s = 0 ∧ (terms a.T a.Q a.Q a.n' 1 (Leg.heads (r.D.leg k)) t : Term (Ord fun _ :
      Fin r.N => 0)).b = 0) from h), zero_mul]

end SingularTermsAtOne

/-- **The data of the joint at `t = 1`**. The finite parts of the two rows, both written for the
functions of the path, differ by the adjoint operator of the equations of the path, applied to `y /
(t - 1) ^ K`, up to a remainder with the coefficients `d i k`. Nothing has to hold exactly: also
the coefficients below `K` may be different from zero, then the price is a bound of a higher Taylor
coefficient of the function at `t = 1`. -/
structure JointAtOneData (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X])
    (r r' : RowFunctions (n := n)) (l : ℕ)
    (G : ℝ → Fin n → ℝ) (δ : ℚ) where
  K : ℕ
  left : SingularTermsAtOne r l K
  right : SingularTermsAtOne r' 0 K
  y : Fin n → ℚ[X]
  d : Fin n → ℕ → ℚ
  w : Fin n → ℚ[X]
  eq : ∀ i, ∑ j : Fin r.N, left.finitePart j * r.S j i - ∑ j : Fin r'.N,
      right.finitePart j * r'.S j i =
    (X - 1) * (derivative (y i * (e i).map (Int.castRingHom ℚ)) +
      ∑ l, y l * (m l i).map (Int.castRingHom ℚ)) -
      (K : ℚ[X]) * (y i * (e i).map (Int.castRingHom ℚ)) +
      (∑ k ∈ range (K + 1), C (d i k) * (X - 1) ^ k + (X - 1) ^ (K + 1) * w i)
  β : Fin n → ℕ → ℚ
  bound : ∀ i, ∀ k ≤ K, d i k ≠ 0 → |tcoef 1 (K - k) fun x => G x i| ≤ β i k
  err : ∑ i, ∑ k ∈ range (K + 1), |d i k| * β i k ≤ δ

/-- The data bound the jump of the product at `t = 1` by `δ`. -/
theorem JointAtOneData.jointAtOne {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]}
    {r r' : RowFunctions (n := n)}
    {l : ℕ} {G : ℝ → Fin n → ℝ} {δ : ℚ} (J : JointAtOneData e m r r' l G δ)
    (hG : Solution (fun i t => (e i).aeval t) (fun i j t => (m i j).aeval t) G) :
    JointAtOne r r' l G δ := by
  intro L L' hL hL'
  have pos {r : RowFunctions (n := n)} {k : ℕ} (a : SingularTermsAtOne r k J.K) :
      (0 : ℝ) < a.R / a.Q := by
    obtain ⟨-, b2, -⟩ := Stored.centred_sound a.centred
    exact div_pos (by exact_mod_cast b2) (by exact_mod_cast a.hQ)
  have cast (p : ℤ[X]) (x : ℝ) : aeval x (p.map (Int.castRingHom ℚ)) = aeval x p := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have key := jump_eq_tcoef (p := 1) (N := J.K) hG one_pos (Q := J.left.pathTerm)
      (Q' := J.right.pathTerm)
    (pos J.left) (pos J.right) (fun i =>
        (analyticAt_id (𝕜 := ℝ) (z := (1 : ℝ))).aeval_polynomial (e i))
    (f := SingularTermsAtOne.pathRow r l) (f' := SingularTermsAtOne.pathRow r' 0)
    (J.left.tendsto_pathRow_sub.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx))
    (J.right.tendsto_pathRow_sub.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx))
    (.of_forall fun x => (sub_add_cancel _ _).symm) (.of_forall fun x => (sub_add_cancel _ _).symm)
    J.left.analyticAt_pathTerm J.right.analyticAt_pathTerm
    (fun t => (polesOk_sound J.left.poles t).1) (fun t => (polesOk_sound J.right.poles t).1)
    (fun t => (polesOk_sound J.left.poles t).2) (fun t => (polesOk_sound J.right.poles t).2)
    (y := fun x i => aeval x (J.y i)) (w := fun x i => ∑ k ∈ range (J.K + 1),
      (J.d i k : ℝ) * (x - 1) ^ k + (x - 1) ^ (J.K + 1) * aeval x (J.w i))
    (analyticAt_pi_iff.2 fun i => (analyticAt_id (𝕜 := ℝ)).aeval_polynomial (J.y i))
    (analyticAt_pi_iff.2 fun i => (Finset.analyticAt_fun_sum _ fun k _ => by fun_prop).fun_add
      (by have := (analyticAt_id (𝕜 := ℝ) (z := (1 : ℝ))).aeval_polynomial (J.w i); fun_prop))
    (.of_forall fun x i => by
      have h1 := congrArg (aeval x) (J.eq i)
      have h2 : deriv (fun x : ℝ => aeval x (J.y i) * aeval x (e i)) x =
          aeval x (derivative (J.y i * (e i).map (Int.castRingHom ℚ))) := by
        rw [← (Polynomial.hasDerivAt_aeval (J.y i * (e i).map (Int.castRingHom ℚ)) x).deriv]
        congr 1
        funext x
        rw [map_mul, cast]
      rw [J.left.finPart_eq, J.right.finPart_eq, ← map_sub, h1, adjRow, h2]
      simp only [map_add, map_sub, map_mul, map_pow, map_sum, map_natCast, aeval_X, map_one, cast,
        aeval_C, eq_ratCast])
    (L := L) (L' := L') (by simpa only [SingularTermsAtOne.pathRow_dot] using hL)
    (by simpa only [SingularTermsAtOne.pathRow_dot] using hL')
  rw [key, tcoef_remainder_dot (hG.smooth 1 (Set.mem_Ioi.2 one_pos)) (r := fun i k => (J.d i k : ℝ))
    (w := fun x i => aeval x (J.w i))
    (analyticAt_pi_iff.2 fun i => (analyticAt_id (𝕜 := ℝ)).aeval_polynomial (J.w i))]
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

end JointOne

end QED.FourLoop.Passage
