/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ComplexDisc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sum of columns with unknown real coefficients on a chain of discs

A solution of a linear system is known up to finitely many real numbers `a c`: on a disc it is close
to `∑ c, a c * P c`, where the columns `P c` are stored vectors of polynomials. The numbers `a c` are
found only at the end of the chain. So every error is a sum `∑ c, |a c| * E c`, with one known number
`E c` for each column.

* `AtCols.path`: the step over a path in one disc. Each column has its own bound of the residuals.
* `AtCols.join`: the step to the next disc. The columns can change by multiples of linear relations
  between the numbers `a c`, for example when one column is eliminated.
* `AtCols.row`: a linear condition for the solution at one point gives an approximate linear equation
  for the numbers `a c`.

There is no special column: a known vector is a column with `a c = 1`.
-/

@[expose] public section

open Finset

namespace QED.Quadrature.ComplexPanel

/-- The right side of a row is linear in the functions. -/
theorem rhs_sum (r : RowD) {C : ℕ} (a : ℕ → ℝ) (F : ℕ → ℕ → ℂ) (T : ℂ) :
    r.rhs (fun j => ∑ c ∈ range C, (a c : ℂ) * F c j) T =
      ∑ c ∈ range C, (a c : ℂ) * r.rhs (F c) T := by
  obtain ⟨D, l⟩ := r
  simp only [RowD.rhs]
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring

/-- The norm of a sum with real coefficients. -/
theorem norm_combo_le {C : ℕ} (a : ℕ → ℝ) {F : ℕ → ℂ} {e : ℕ → ℝ} (h : ∀ c < C, ‖F c‖ ≤ e c) :
    ‖∑ c ∈ range C, (a c : ℂ) * F c‖ ≤ ∑ c ∈ range C, |a c| * e c :=
  norm_sum_le_of_le _ fun c hc => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h c (mem_range.1 hc)) (abs_nonneg _)

/-- **The solution is a sum of columns.** At the point `z` of the disc the functions `Z i`, `i < N`,
are the sums of the `C` columns `A c` with the real coefficients `a c`, up to the errors `E c` of the
columns times the weights. -/
def AtCols (P : Panel) (N C : ℕ) (Z : ℕ → ℂ → ℂ) (a : ℕ → ℝ) (A : ℕ → ℕ → ℂ → ℂ) (z : ℂ)
    (E : ℕ → ℝ) : Prop :=
  ∀ i < N, ‖Z i (P.ptC z) - ∑ c ∈ range C, (a c : ℂ) * A c i z‖ ≤
    (P.wt.getD i 0 : ℝ) * ∑ c ∈ range C, |a c| * E c

theorem AtCols.mono {P : Panel} {N C : ℕ} {Z : ℕ → ℂ → ℂ} {a : ℕ → ℝ} {A : ℕ → ℕ → ℂ → ℂ} {z : ℂ}
    {E E' : ℕ → ℝ} (h : AtCols P N C Z a A z E) (hE : ∀ c < C, E c ≤ E' c) :
    AtCols P N C Z a A z E' := fun i hi => (h i hi).trans <|
  mul_le_mul_of_nonneg_left (sum_le_sum fun c hc =>
    mul_le_mul_of_nonneg_left (hE c (mem_range.1 hc)) (abs_nonneg _)) (Nat.cast_nonneg _)

/-- **The step over a path in the disc.** The columns solve the system up to the errors `ρ c`. The
growth is the same for all columns. -/
theorem AtCols.path {P : Panel} {S : List RowD} {N C Y : ℕ} {L : List Leg} {c₀ c₁ : P2 ℤ}
    {q₀ q₁ : ℕ} (hm : 0 < P.m) (hY : 0 < Y) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hL : ∀ l ∈ L, l.side = true ∧ growTest P S N Y l = true) (hc : chain c₁ q₁ L c₀ q₀ = true)
    {Z : ℕ → ℂ → ℂ} (hZ : SolvesOn P S N L Z) {a : ℕ → ℝ} {A A' : ℕ → ℕ → ℂ → ℂ} {ρ E E' : ℕ → ℝ}
    (hA : ∀ c < C, ∀ i z, HasDerivAt (A c i) (A' c i z) z)
    (hρ : ∀ c < C, 0 ≤ ρ c) (hE : ∀ c < C, 0 ≤ E c)
    (hr : ∀ c < C, Solves' P S N L (A c) (A' c) (ρ c))
    (hE' : ∀ c < C, Real.exp (2 * (growthSum L : ℕ) / Y) * (E c + 2 * L.length * ρ c) ≤ E' c)
    (h : AtCols P N C Z a A ((c₀.re + c₀.im * Complex.I) / q₀) E) :
    AtCols P N C Z a A ((c₁.re + c₁.im * Complex.I) / q₁) E' := by
  have h0 (e : ℕ → ℝ) (he : ∀ c < C, 0 ≤ e c) : 0 ≤ ∑ c ∈ range C, |a c| * e c :=
    sum_nonneg fun c hc => mul_nonneg (abs_nonneg _) (he c (mem_range.1 hc))
  have key := legs (P := P) (S := S) (N := N) (Z := Z)
    (A := fun i z => ∑ c ∈ range C, (a c : ℂ) * A c i z)
    (A' := fun i z => ∑ c ∈ range C, (a c : ℂ) * A' c i z)
    (ρ := ∑ c ∈ range C, |a c| * ρ c) hm hY hq₁ (h0 ρ hρ)
    (fun i z => HasDerivAt.fun_sum fun c hc => (hA c (mem_range.1 hc) i z).const_mul _)
    L c₀ q₀ (∑ c ∈ range C, |a c| * E c) hq₀ (h0 E hE) hL hc
    (fun l hl x hx i hi hne => by
      have e1 : l.dir * (∑ c ∈ range C, (a c : ℂ) * A' c i (l.z x) - P.dir *
          (S.getD i ⟨[], []⟩).rhs (fun j => ∑ c ∈ range C, (a c : ℂ) * A c j (l.z x))
            (P.ptC (l.z x))) =
          ∑ c ∈ range C, (a c : ℂ) * (l.dir * (A' c i (l.z x) - P.dir *
            (S.getD i ⟨[], []⟩).rhs (fun j => A c j (l.z x)) (P.ptC (l.z x)))) := by
        rw [rhs_sum _ a fun c j => A c j (l.z x), mul_sum, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun c _ => by ring
      rw [e1, mul_sum]
      refine (norm_combo_le a fun c hc => hr c hc l hl x hx i hi hne).trans_eq ?_
      exact sum_congr rfl fun c _ => by ring) hZ h
  intro i hi
  refine (key i hi).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun c hc => ?_
  have := mul_le_mul_of_nonneg_left (hE' c (mem_range.1 hc)) (abs_nonneg (a c))
  refine le_of_eq_of_le ?_ this
  ring

/-- **The step to the next disc.** At the common point the old columns `A c` are the new columns
`B c`, plus the multiples `μ k c` of `K` vectors `Q k`, up to `ε c` times the new weights. The numbers
`a c` satisfy the linear relations with the coefficients `μ k c` up to `∑ c, |a c| * η k c`; so the
vectors `Q k` add only a small error. To eliminate the column `j` with one relation, take
`Q = A j / μ j` and `B j = 0`. -/
theorem AtCols.join {P P' : Panel} {N C K : ℕ} {Z : ℕ → ℂ → ℂ} {a : ℕ → ℝ} {A B : ℕ → ℕ → ℂ → ℂ}
    {z z' : ℂ} {E E' ε : ℕ → ℝ} (h : AtCols P N C Z a A z E) (hz : P.ptC z = P'.ptC z')
    {μ η : ℕ → ℕ → ℝ} (hrel : ∀ k < K, |∑ c ∈ range C, a c * μ k c| ≤ ∑ c ∈ range C, |a c| * η k c)
    {Q : ℕ → ℕ → ℂ} {q : ℕ → ℝ} (hQ : ∀ k < K, ∀ i < N, ‖Q k i‖ ≤ (P'.wt.getD i 0 : ℝ) * q k)
    (hB : ∀ c < C, ∀ i < N, ‖A c i z - (B c i z' + ∑ k ∈ range K, (μ k c : ℂ) * Q k i)‖ ≤
      (P'.wt.getD i 0 : ℝ) * ε c) {Λ : ℝ}
    (hw : ∀ i < N, (P.wt.getD i 0 : ℝ) ≤ Λ * P'.wt.getD i 0) (hE : ∀ c < C, 0 ≤ E c)
    (hE' : ∀ c < C, Λ * E c + ∑ k ∈ range K, q k * η k c + ε c ≤ E' c) :
    AtCols P' N C Z a B z' E' := by
  intro i hi
  set w : ℝ := (P'.wt.getD i 0 : ℝ) with hwdef
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  have e1 : Z i (P'.ptC z') - ∑ c ∈ range C, (a c : ℂ) * B c i z' =
      (Z i (P.ptC z) - ∑ c ∈ range C, (a c : ℂ) * A c i z) +
      ∑ c ∈ range C, (a c : ℂ) * (A c i z - (B c i z' + ∑ k ∈ range K, (μ k c : ℂ) * Q k i)) +
      ∑ k ∈ range K, ((∑ c ∈ range C, a c * μ k c : ℝ) : ℂ) * Q k i := by
    have e2 : ∑ k ∈ range K, ((∑ c ∈ range C, a c * μ k c : ℝ) : ℂ) * Q k i =
        ∑ c ∈ range C, (a c : ℂ) * ∑ k ∈ range K, (μ k c : ℂ) * Q k i := by
      push_cast
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun k _ => by ring
    rw [e2, hz]
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    ring
  have k1 := (h i hi).trans (mul_le_mul_of_nonneg_right (hw i hi) (sum_nonneg fun c hc =>
    mul_nonneg (abs_nonneg (a c)) (hE c (mem_range.1 hc))))
  have k2 := norm_combo_le a fun c hc => hB c hc i hi
  have k3 : ‖∑ k ∈ range K, ((∑ c ∈ range C, a c * μ k c : ℝ) : ℂ) * Q k i‖ ≤
      ∑ k ∈ range K, (∑ c ∈ range C, |a c| * η k c) * (w * q k) :=
    norm_sum_le_of_le _ fun k hk => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hk' := mem_range.1 hk
      exact mul_le_mul (hrel k hk') (hQ k hk' i hi) (norm_nonneg _) ((abs_nonneg _).trans (hrel k hk'))
  rw [e1]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k1 k2)) k3)).trans ?_
  have e3 : ∑ k ∈ range K, (∑ c ∈ range C, |a c| * η k c) * (w * q k) =
      w * ∑ c ∈ range C, |a c| * ∑ k ∈ range K, q k * η k c := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun k _ => by ring
  have e4 : ∑ c ∈ range C, |a c| * (w * ε c) = w * ∑ c ∈ range C, |a c| * ε c := by
    rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
  rw [e3, e4, mul_comm Λ w, mul_assoc w, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hw0
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  have := mul_le_mul_of_nonneg_left (hE' c (mem_range.1 hc)) (abs_nonneg (a c))
  linarith

/-- **A linear condition at one point.** The row `m` acts on the differences between the functions
and known vectors `∑ c, a c * V c i` (often only one of the `V c` is not zero, or none). The value is
`b` up to `β`, and up to `ε M` for every bound `M` of the differences in units of `u`. The result is an
equation for the numbers `a c` with the coefficients `M c` and the errors `δ c`. -/
theorem AtCols.row {P : Panel} {N C : ℕ} {Z : ℕ → ℂ → ℂ} {a : ℕ → ℝ} {A : ℕ → ℕ → ℂ → ℂ} {z : ℂ}
    {E : ℕ → ℝ} (h : AtCols P N C Z a A z E) {m u : ℕ → ℝ} {V : ℕ → ℕ → ℂ} {b β ε : ℝ}
    (hrow : ∀ M : ℝ, (∀ i < N, ‖Z i (P.ptC z) - ∑ c ∈ range C, (a c : ℂ) * V c i‖ ≤ u i * M) →
      ‖∑ i ∈ range N, (m i : ℂ) * (Z i (P.ptC z) - ∑ c ∈ range C, (a c : ℂ) * V c i) - b‖ ≤
        ε * M + β) {s M r δ : ℕ → ℝ}
    (hs : ∀ c < C, ∀ i < N, ‖A c i z - V c i‖ + P.wt.getD i 0 * E c ≤ u i * s c)
    (hM : ∀ c < C, ‖∑ i ∈ range N, (m i : ℂ) * (A c i z - V c i) - M c‖ ≤ r c)
    (hδ : ∀ c < C, (∑ i ∈ range N, |m i| * P.wt.getD i 0) * E c + ε * s c + r c ≤ δ c) :
    |∑ c ∈ range C, a c * M c - b| ≤ β + ∑ c ∈ range C, |a c| * δ c := by
  set D : ℕ → ℂ := fun i => Z i (P.ptC z) - ∑ c ∈ range C, (a c : ℂ) * A c i z with hD
  have e1 (i : ℕ) : Z i (P.ptC z) - ∑ c ∈ range C, (a c : ℂ) * V c i =
      D i + ∑ c ∈ range C, (a c : ℂ) * (A c i z - V c i) := by
    simp only [hD, mul_sub, sum_sub_distrib]; ring
  have k1 := hrow (∑ c ∈ range C, |a c| * s c) fun i hi => by
    rw [e1, mul_sum]
    refine (norm_add_le _ _).trans ((add_le_add (h i hi) (norm_combo_le a fun c _ => le_rfl)).trans ?_)
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun c hc => ?_
    have := mul_le_mul_of_nonneg_left (hs c (mem_range.1 hc) i hi) (abs_nonneg (a c))
    linarith
  have k2 : ‖∑ i ∈ range N, (m i : ℂ) * D i‖ ≤
      (∑ i ∈ range N, |m i| * P.wt.getD i 0) * ∑ c ∈ range C, |a c| * E c := by
    rw [sum_mul]
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i (mem_range.1 hi)) (abs_nonneg _)
  have k3 := norm_combo_le a hM
  have e2 : ((∑ c ∈ range C, a c * M c - b : ℝ) : ℂ) =
      (∑ i ∈ range N, (m i : ℂ) * (Z i (P.ptC z) - ∑ c ∈ range C, (a c : ℂ) * V c i) - b) -
      ∑ i ∈ range N, (m i : ℂ) * D i -
      ∑ c ∈ range C, (a c : ℂ) * (∑ i ∈ range N, (m i : ℂ) * (A c i z - V c i) - M c) := by
    have e3 : ∑ i ∈ range N, (m i : ℂ) * ∑ c ∈ range C, (a c : ℂ) * (A c i z - V c i) =
        ∑ c ∈ range C, (a c : ℂ) * ∑ i ∈ range N, (m i : ℂ) * (A c i z - V c i) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => by ring
    simp only [e1, mul_add, sum_add_distrib, e3]
    simp only [mul_sub, sum_sub_distrib]
    push_cast
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e2]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add k1 k2)) k3).trans ?_)
  have e4 : ε * ∑ c ∈ range C, |a c| * s c + β +
      (∑ i ∈ range N, |m i| * P.wt.getD i 0) * ∑ c ∈ range C, |a c| * E c +
      ∑ c ∈ range C, |a c| * r c =
      β + ∑ c ∈ range C, |a c| * ((∑ i ∈ range N, |m i| * P.wt.getD i 0) * E c + ε * s c + r c) := by
    simp only [mul_add, sum_add_distrib, mul_sum (range C)]
    rw [show ∑ c ∈ range C, |a c| * (ε * s c) = ∑ c ∈ range C, ε * (|a c| * s c) from
      sum_congr rfl fun c _ => by ring, show ∑ c ∈ range C, |a c| *
        ((∑ i ∈ range N, |m i| * P.wt.getD i 0) * E c) = ∑ c ∈ range C,
          (∑ i ∈ range N, |m i| * P.wt.getD i 0) * (|a c| * E c) from
      sum_congr rfl fun c _ => by ring]
    ring
  rw [e4]
  exact add_le_add le_rfl (sum_le_sum fun c hc =>
    mul_le_mul_of_nonneg_left (hδ c (mem_range.1 hc)) (abs_nonneg _))

end QED.Quadrature.ComplexPanel
end
