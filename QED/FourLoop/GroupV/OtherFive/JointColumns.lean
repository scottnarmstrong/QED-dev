/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointDimension

/-!
# Combining relations before the dimension limit

The multipliers, individual rows and auxiliary values may have poles.
Only the contracted coefficients on the functions and slopes need
limits. An auxiliary column with zero coefficient after contraction
requires no bound on its value.
-/

open Finset Filter Topology
open QED.FourLoop.SetThree.Num (toFour)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

variable {n : ℕ} {D : Family n}

/-- A finite linear combination with rows indexed by numbers. -/
def combine {ι : Type} (R : Finset ℕ) (f : ℕ → ℝ) (A : ℕ → ι → ℝ) (i : ι) : ℝ :=
  ∑ r ∈ R, f r * A r i

/-- Contract the multipliers before evaluating the columns. -/
theorem combine_eval {ι : Type} (R : Finset ℕ) (K : Finset ι)
    (f : ℕ → ℝ) (A : ℕ → ι → ℝ) (X : ι → ℝ) :
    ∑ i ∈ K, combine R f A i * X i = ∑ r ∈ R, f r * ∑ i ∈ K, A r i * X i := by
  simp only [combine, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

/-- The columns of the relation tests at one path point. Auxiliary values `X`
can be left as they are, including values that diverge in the dimension limit. -/
structure Witness (D : Family n) (t : ℝ) where
  rows : Finset ℕ
  labels : Finset ℕ
  mult : ℝ → ℕ → ℝ
  A : ℝ → ℕ → Fin n → ℝ
  B : ℝ → ℕ → Fin n → ℝ
  C : ℝ → ℕ → ℕ → ℝ
  X : ℝ → ℕ → ℝ
  valid : ∀ᶠ d in toFour, ∀ r ∈ rows,
    D.defect t (A d r) (B d r) d = ∑ k ∈ labels, C d r k * X d k

namespace Witness

variable {t : ℝ} (H : Witness D t)

/-- Require convergence only after contracting the multipliers. -/
structure Projects (w b : Fin n → ℝ) : Prop where
  slopes : ∀ i, Tendsto (fun d => combine H.rows (H.mult d) (H.A d) i) toFour (𝓝 (w i))
  values : ∀ i, Tendsto (fun d => combine H.rows (H.mult d) (H.B d) i) toFour (𝓝 (b i))

/-- Signed residual in the auxiliary columns. -/
noncomputable def rest (d : ℝ) : ℝ :=
  ∑ k ∈ H.labels, combine H.rows (H.mult d) (H.C d) k * H.X d k

/-- A finite contraction, including the two physical normalization factors. -/
theorem rest_eq : ∀ᶠ d in toFour,
    H.rest d = D.defect t (combine H.rows (H.mult d) (H.A d))
      (combine H.rows (H.mult d) (H.B d)) d := by
  filter_upwards [H.valid] with d hd
  rw [rest, combine_eval, Family.defect, combine_eval, combine_eval, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [← hd r hr, Family.defect]
  ring

/-- The use of the limit is local to one point of the path. -/
theorem rest_limit (ext : ∀ i, Regular (D.side i)) (ht : 0 < t) (h1 : t ≠ 1)
    {w b : Fin n → ℝ} (p : H.Projects w b) :
    Tendsto H.rest toFour
      (𝓝 (Family.scale t * (∑ i, w i * deriv (fun x => D.value x i) t -
        ∑ i, b i * D.value t i))) := by
  have ha := tendsto_finsetSum (univ : Finset (Fin n)) fun i _ =>
    (p.slopes i).mul (((D.limits (ext i)).2 t ht).2 h1)
  have hb := tendsto_finsetSum (univ : Finset (Fin n)) fun i _ =>
    (p.values i).mul ((D.limits (ext i)).2 t ht).1
  refine ((ha.sub (hb.const_mul (Family.scale t))).congr' ?_).trans_eq (congrArg 𝓝 ?_)
  · filter_upwards [H.rest_eq] with d hd
    exact hd.symm
  simp only [mul_sub, mul_sum]
  exact congrArg (· - _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

/-- A signed bound after collecting the auxiliary columns. -/
theorem action (ext : ∀ i, Regular (D.side i)) (ht : 0 < t) (h1 : t ≠ 1)
    {w b : Fin n → ℝ} (p : H.Projects w b) {δ : ℝ} {r : ℝ → ℝ}
    (hr : Tendsto r toFour (𝓝 0))
    (h : ∃ᶠ d in toFour, |H.rest d| ≤ |Family.scale t| * δ + r d) :
    Action D.value t w b δ := by
  have ha := (H.rest_limit ext ht h1 p).abs
  have hb := hr.const_add (|Family.scale t| * δ)
  have he := le_of_tendsto_of_tendsto_of_frequently ha hb h
  rw [abs_mul, add_zero] at he
  exact le_of_mul_le_mul_left he (abs_pos.mpr (by
    unfold Family.scale
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h1.symm))))

/-- No analytic assertion is needed for any auxiliary label if its coefficient cancels. -/
theorem action_of_cancel (ext : ∀ i, Regular (D.side i)) (ht : 0 < t) (h1 : t ≠ 1)
    {w b : Fin n → ℝ} (p : H.Projects w b)
    (hc : ∃ᶠ d in toFour, ∀ k ∈ H.labels, combine H.rows (H.mult d) (H.C d) k = 0) :
    Action D.value t w b 0 := by
  apply H.action ext ht h1 p (r := fun _ => 0) tendsto_const_nhds
  refine hc.mono fun d hd => ?_
  have he : H.rest d = 0 := sum_eq_zero fun k hk => by rw [hd k hk, zero_mul]
  simp [he]

end Witness

/-- A directional test with only the `i`th slope and zero tolerance gives
one of the exact equations, if that is the chosen route. -/
theorem equation_of_action {G : ℝ → Fin n → ℝ} {e : Fin n → Polynomial ℤ}
    {m : Fin n → Fin n → Polynomial ℤ} {i : Fin n} {t : ℝ}
    (h : Action G t (fun j => if j = i then (e i).aeval t else 0)
      (fun j => (m i j).aeval t) 0) : EquationAt G e m i t := by
  unfold Action at h
  simpa [ite_mul, sub_eq_zero, EquationAt] using h

end QED.FourLoop.GroupV.OtherFive
