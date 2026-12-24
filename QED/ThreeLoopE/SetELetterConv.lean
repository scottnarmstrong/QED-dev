/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetELetterBlock
public import QED.ThreeLoopE.SetELetterF3c
public import QED.ThreeLoopE.SetELetterAD
public import QED.ThreeLoopE.SetELetterBG
public import QED.ThreeLoopE.SetELetterJ2
import QED.ThreeLoopE.SetEOneFix
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases

/-!
# The two-loop vertex letters: convergence and values

The lines of every two-loop vertex block have the momenta `(1, 0)`, `(0, 1)`, `(1, 1)`, and at most
two lines have the same momentum. With `p₁, p₂, p₃` the sums of the parameters of the three kinds,
the determinant is `a b + a p₂ + b p₁ + (a + b) p₃ + p₁ p₂ + p₁ p₃ + p₂ p₃`, so its square is at
least a constant times `∏ (1 + x i)`, and `loopU ^ (-s)` is integrable for `s > 2`, that is `d > 4`.
The certificates then give the values of the letters.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.Engine

/-- Convergence from a lower bound of the square of the determinant. -/
theorem loop_conv {n : ℕ} {U : (Fin n → ℝ) → ℝ} (hc : ContinuousOn U (orth (Fin n))) {m s : ℝ}
    (hm : 0 < m) (hs : 2 < s) (h0 : ∀ x ∈ orth (Fin n), 0 < U x)
    (h : ∀ x ∈ orth (Fin n), m * ∏ i, (1 + x i) ≤ U x ^ 2) :
    IntegrableOn (fun x => U x ^ (-s)) (orth (Fin n)) := by
  have hp : Integrable (fun x : Fin n → ℝ => ∏ i, (1 + x i) ^ (-(s / 2)))
      ((volume : Measure (Fin n → ℝ)).restrict (orth (Fin n))) := by
    rw [orth, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun i => (OneFix.integral_shift (by linarith) one_pos).1
  refine Integrable.mono' (hp.const_mul (m ^ (-(s / 2))))
    ((hc.rpow_const fun x hx => .inl (h0 x hx).ne').aestronglyMeasurable measurableSet_orth) ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  have hx' := mem_orth.1 hx
  have hU := h0 x hx
  have h1 : ∀ i, 0 < 1 + x i := fun i => by linarith [hx' i]
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hU _),
    Real.finsetProd_rpow _ _ fun i _ => (h1 i).le,
    ← Real.mul_rpow hm.le (Finset.prod_nonneg fun i _ => (h1 i).le)]
  have e : U x ^ (-s) = (U x ^ 2) ^ (-(s / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le]; congr 1; push_cast; ring
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hm (Finset.prod_pos fun i _ => h1 i)) (h x hx)
    (by linarith)

/-- The determinant of a block whose lines have the momenta `(1, 0)`, `(0, 1)`, `(1, 1)`, in the
sums `p, q, r` of their parameters. -/
def triU (a b p q r : ℝ) : ℝ := (a + p + r) * (b + q + r) - r ^ 2

/-- Every pair of the three sums is controlled. -/
def TriBound (a b m : ℝ) : Prop := ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r →
  m * ((1 + p) * (1 + q)) ≤ triU a b p q r ∧ m * ((1 + p) * (1 + r)) ≤ triU a b p q r ∧
    m * ((1 + q) * (1 + r)) ≤ triU a b p q r

theorem exists_triBound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ m, 0 < m ∧ TriBound a b m := by
  obtain ⟨m, hm, h1, h2, h3⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ m ≤ a ∧ m ≤ b :=
    ⟨min 1 (min a b), by positivity, by simp, by simp, by simp⟩
  refine ⟨m ^ 2, by positivity, fun p q r hp hq hr => ?_⟩
  have k0 : m ^ 2 ≤ 1 := pow_le_one₀ hm.le h1
  have k1 : m ^ 2 ≤ a := by nlinarith
  have k2 : m ^ 2 ≤ b := by nlinarith
  have k3 : m ^ 2 ≤ a * b := by nlinarith
  have e : triU a b p q r = a * b + a * q + b * p + a * r + b * r + p * q + p * r + q * r := by
    unfold triU; ring
  have j1 := mul_nonneg (sub_nonneg.2 k1) hq
  have j2 := mul_nonneg (sub_nonneg.2 k2) hp
  have j3 := mul_nonneg (sub_nonneg.2 k1) hr
  have j4 := mul_nonneg hb.le hr
  have j5 := mul_nonneg (sub_nonneg.2 k0) (mul_nonneg hp hq)
  have j6 := mul_nonneg (sub_nonneg.2 k0) (mul_nonneg hp hr)
  have j7 := mul_nonneg (sub_nonneg.2 k0) (mul_nonneg hq hr)
  have j8 := mul_nonneg ha.le hq
  have j9 := mul_nonneg hb.le hp
  have i1 := mul_nonneg hp hq
  have i2 := mul_nonneg hp hr
  have i3 := mul_nonneg hq hr
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Two lines of one kind and one of each other kind. -/
theorem sq_two_one_one {m U x x' y z : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hx' : 0 ≤ x') (hy : 0 ≤ y)
    (hz : 0 ≤ z) (h1 : m * ((1 + (x + x')) * (1 + y)) ≤ U)
    (h2 : m * ((1 + (x + x')) * (1 + z)) ≤ U) :
    m ^ 2 * ((1 + x) * (1 + x') * (1 + y) * (1 + z)) ≤ U ^ 2 := by
  have h3 : (1 + x) * (1 + x') ≤ (1 + (x + x')) ^ 2 := by nlinarith [mul_nonneg hx hx']
  calc m ^ 2 * ((1 + x) * (1 + x') * (1 + y) * (1 + z))
      ≤ m ^ 2 * ((1 + (x + x')) ^ 2 * (1 + y) * (1 + z)) := by gcongr
    _ = m * ((1 + (x + x')) * (1 + y)) * (m * ((1 + (x + x')) * (1 + z))) := by ring
    _ ≤ U * U := mul_le_mul h1 h2 (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans h1)
    _ = U ^ 2 := by ring

/-- Two lines of one kind and two of another. -/
theorem sq_two_two {m U x x' y y' : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hx' : 0 ≤ x') (hy : 0 ≤ y)
    (hy' : 0 ≤ y') (h : m * ((1 + (x + x')) * (1 + (y + y'))) ≤ U) :
    m ^ 2 * ((1 + x) * (1 + x') * (1 + y) * (1 + y')) ≤ U ^ 2 := by
  have h3 : (1 + x) * (1 + x') ≤ (1 + (x + x')) ^ 2 := by nlinarith [mul_nonneg hx hx']
  have h4 : (1 + y) * (1 + y') ≤ (1 + (y + y')) ^ 2 := by nlinarith [mul_nonneg hy hy']
  calc m ^ 2 * ((1 + x) * (1 + x') * (1 + y) * (1 + y'))
      = m ^ 2 * (((1 + x) * (1 + x')) * ((1 + y) * (1 + y'))) := by ring
    _ ≤ m ^ 2 * ((1 + (x + x')) ^ 2 * (1 + (y + y')) ^ 2) := by gcongr
    _ = (m * ((1 + (x + x')) * (1 + (y + y')))) ^ 2 := by ring
    _ ≤ U ^ 2 := pow_le_pow_left₀ (by positivity) h 2

/-- The powers of the determinant that the letters need are integrable. -/
def VtxConv (q : List (ℤ × ℤ)) : Prop := ∀ a b s : ℝ, 0 < a → 0 < b → 2 < s →
  IntegrableOn (fun x => loopU (vtxU q) (vtxV q) a b x ^ (-s)) (orth (Fin q.length))

theorem vtxConv_of {q : List (ℤ × ℤ)} (h : ∀ a b m : ℝ, 0 < m → TriBound a b m →
    ∀ x : Fin q.length → ℝ, (∀ i, 0 < x i) →
      m ^ 2 * ∏ i, (1 + x i) ≤ loopU (vtxU q) (vtxV q) a b x ^ 2) : VtxConv q := by
  intro a b s ha hb hs
  obtain ⟨m, hm, hT⟩ := exists_triBound ha hb
  exact loop_conv continuousOn_loopU (pow_pos hm 2) hs
    (fun x hx => loopU_pos ha hb (mem_orth.1 hx)) fun x hx => h a b m hm hT x (mem_orth.1 hx)

/-- The determinant from the sums over the three kinds of lines. -/
theorem loopU_eq_triU {n : ℕ} {u v : Fin n → ℝ} {a b : ℝ} {x : Fin n → ℝ} {p q r : ℝ}
    (h0 : ∑ i, x i * u i ^ 2 = p + r) (h1 : ∑ i, x i * v i ^ 2 = q + r)
    (h2 : ∑ i, x i * (u i * v i) = r) : loopU u v a b x = triU a b p q r := by
  simp only [loopU, loop00, loop01, loop11, h0, h1, h2, triU]; ring

theorem cPq_conv : VtxConv cPq := by
  refine vtxConv_of fun a b m hm hT (x : Fin 4 → ℝ) (hx : ∀ i : Fin 4, 0 < x i) => ?_
  change m ^ 2 * ∏ i : Fin 4, (1 + x i) ≤
    loopU (n := 4) (fun i => (cPq.getD i (0, 0)).1) (fun i => (cPq.getD i (0, 0)).2) a b x ^ 2
  have h := hT (x 0) (x 3) (x 1 + x 2) (hx 0).le
    (hx 3).le (add_pos (hx 1) (hx 2)).le
  rw [loopU_eq_triU (p := x 0) (q := x 3) (r := x 1 + x 2)
    (by simp [cPq, Fin.sum_univ_succ])
    (by simp [cPq, Fin.sum_univ_succ]; ring)
    (by simp [cPq, Fin.sum_univ_succ])]
  refine le_trans (le_of_eq ?_) (sq_two_one_one hm (hx 1).le (hx 2).le (hx 0).le (hx 3).le
    (U := triU a b (x 0) (x 3) (x 1 + x 2))
    (by simpa [mul_comm, mul_left_comm] using h.2.1)
    (by simpa [mul_comm, mul_left_comm] using h.2.2))
  simp only [Fin.prod_univ_four]; ring

theorem aPq_conv : VtxConv aPq := by
  refine vtxConv_of fun a b m hm hT (x : Fin 4 → ℝ) (hx : ∀ i : Fin 4, 0 < x i) => ?_
  change m ^ 2 * ∏ i : Fin 4, (1 + x i) ≤
    loopU (n := 4) (fun i => (aPq.getD i (0, 0)).1) (fun i => (aPq.getD i (0, 0)).2) a b x ^ 2
  have h := hT (x 0 + x 1) (x 3) (x 2) (add_pos (hx 0) (hx 1)).le
    (hx 3).le (hx 2).le
  rw [loopU_eq_triU (p := x 0 + x 1) (q := x 3) (r := x 2)
    (by simp [aPq, Fin.sum_univ_succ]; ring)
    (by simp [aPq, Fin.sum_univ_succ]; ring)
    (by simp [aPq, Fin.sum_univ_succ])]
  refine le_trans (le_of_eq ?_) (sq_two_one_one hm (hx 0).le (hx 1).le (hx 3).le (hx 2).le
    (U := triU a b (x 0 + x 1) (x 3) (x 2))
    (by simpa [mul_comm, mul_left_comm] using h.1)
    (by simpa [mul_comm, mul_left_comm] using h.2.1))
  simp only [Fin.prod_univ_four]; ring

theorem aQq_conv : VtxConv aQq := by
  refine vtxConv_of fun a b m hm hT (x : Fin 4 → ℝ) (hx : ∀ i : Fin 4, 0 < x i) => ?_
  change m ^ 2 * ∏ i : Fin 4, (1 + x i) ≤
    loopU (n := 4) (fun i => (aQq.getD i (0, 0)).1) (fun i => (aQq.getD i (0, 0)).2) a b x ^ 2
  have h := hT (x 0) (x 2 + x 3) (x 1) (hx 0).le
    (add_pos (hx 2) (hx 3)).le (hx 1).le
  rw [loopU_eq_triU (p := x 0) (q := x 2 + x 3) (r := x 1)
    (by simp [aQq, Fin.sum_univ_succ])
    (by simp [aQq, Fin.sum_univ_succ]; ring)
    (by simp [aQq, Fin.sum_univ_succ])]
  refine le_trans (le_of_eq ?_) (sq_two_one_one hm (hx 2).le (hx 3).le (hx 0).le (hx 1).le
    (U := triU a b (x 0) (x 2 + x 3) (x 1))
    (by simpa [mul_comm, mul_left_comm] using h.1)
    (by simpa [mul_comm, mul_left_comm] using h.2.2))
  simp only [Fin.prod_univ_four]; ring

theorem dQq_conv : VtxConv dQq := by
  refine vtxConv_of fun a b m hm hT (x : Fin 4 → ℝ) (hx : ∀ i : Fin 4, 0 < x i) => ?_
  change m ^ 2 * ∏ i : Fin 4, (1 + x i) ≤
    loopU (n := 4) (fun i => (dQq.getD i (0, 0)).1) (fun i => (dQq.getD i (0, 0)).2) a b x ^ 2
  have h := hT (x 0 + x 1) (x 3) (x 2) (add_pos (hx 0) (hx 1)).le
    (hx 3).le (hx 2).le
  rw [loopU_eq_triU (p := x 0 + x 1) (q := x 3) (r := x 2)
    (by simp [dQq, Fin.sum_univ_succ]; ring)
    (by simp [dQq, Fin.sum_univ_succ]; ring)
    (by simp [dQq, Fin.sum_univ_succ])]
  refine le_trans (le_of_eq ?_) (sq_two_one_one hm (hx 0).le (hx 1).le (hx 3).le (hx 2).le
    (U := triU a b (x 0 + x 1) (x 3) (x 2))
    (by simpa [mul_comm, mul_left_comm] using h.1)
    (by simpa [mul_comm, mul_left_comm] using h.2.1))
  simp only [Fin.prod_univ_four]; ring

theorem dPq_conv : VtxConv dPq := by
  refine vtxConv_of fun a b m hm hT (x : Fin 4 → ℝ) (hx : ∀ i : Fin 4, 0 < x i) => ?_
  change m ^ 2 * ∏ i : Fin 4, (1 + x i) ≤
    loopU (n := 4) (fun i => (dPq.getD i (0, 0)).1) (fun i => (dPq.getD i (0, 0)).2) a b x ^ 2
  have h := hT (x 0 + x 3) (0) (x 1 + x 2) (add_pos (hx 0) (hx 3)).le
    le_rfl (add_pos (hx 1) (hx 2)).le
  rw [loopU_eq_triU (p := x 0 + x 3) (q := 0) (r := x 1 + x 2)
    (by simp [dPq, Fin.sum_univ_succ]; ring)
    (by simp [dPq, Fin.sum_univ_succ])
    (by simp [dPq, Fin.sum_univ_succ])]
  refine le_trans (le_of_eq ?_) (sq_two_two hm (hx 0).le (hx 3).le (hx 1).le (hx 2).le
    (U := triU a b (x 0 + x 3) (0) (x 1 + x 2))
    (by simpa [mul_comm, mul_left_comm] using h.2.1))
  simp only [Fin.prod_univ_four]; ring

theorem bPq_conv : VtxConv bPq := by
  refine vtxConv_of fun a b m hm hT (x : Fin 3 → ℝ) (hx : ∀ i : Fin 3, 0 < x i) => ?_
  change m ^ 2 * ∏ i : Fin 3, (1 + x i) ≤
    loopU (n := 3) (fun i => (bPq.getD i (0, 0)).1) (fun i => (bPq.getD i (0, 0)).2) a b x ^ 2
  have h := hT (x 0 + x 1) (0) (x 2) (add_pos (hx 0) (hx 1)).le
    le_rfl (hx 2).le
  rw [loopU_eq_triU (p := x 0 + x 1) (q := 0) (r := x 2)
    (by simp [bPq, Fin.sum_univ_succ]; ring)
    (by simp [bPq, Fin.sum_univ_succ])
    (by simp [bPq, Fin.sum_univ_succ])]
  refine le_trans (le_of_eq ?_) (sq_two_one_one hm (hx 0).le (hx 1).le le_rfl (hx 2).le
    (U := triU a b (x 0 + x 1) (0) (x 2))
    (by simpa [mul_comm, mul_left_comm] using h.1)
    (by simpa [mul_comm, mul_left_comm] using h.2.1))
  simp only [Fin.prod_univ_three]; ring

theorem gPq_conv : VtxConv gPq := by
  refine vtxConv_of fun a b m hm hT (x : Fin 3 → ℝ) (hx : ∀ i : Fin 3, 0 < x i) => ?_
  change m ^ 2 * ∏ i : Fin 3, (1 + x i) ≤
    loopU (n := 3) (fun i => (gPq.getD i (0, 0)).1) (fun i => (gPq.getD i (0, 0)).2) a b x ^ 2
  have h := hT (x 0 + x 2) (0) (x 1) (add_pos (hx 0) (hx 2)).le
    le_rfl (hx 1).le
  rw [loopU_eq_triU (p := x 0 + x 2) (q := 0) (r := x 1)
    (by simp [gPq, Fin.sum_univ_succ]; ring)
    (by simp [gPq, Fin.sum_univ_succ])
    (by simp [gPq, Fin.sum_univ_succ])]
  refine le_trans (le_of_eq ?_) (sq_two_one_one hm (hx 0).le (hx 2).le le_rfl (hx 1).le
    (U := triU a b (x 0 + x 2) (0) (x 1))
    (by simpa [mul_comm, mul_left_comm] using h.1)
    (by simpa [mul_comm, mul_left_comm] using h.2.1))
  simp only [Fin.prod_univ_three]; ring

theorem gQq_conv : VtxConv gQq := by
  refine vtxConv_of fun a b m hm hT (x : Fin 3 → ℝ) (hx : ∀ i : Fin 3, 0 < x i) => ?_
  change m ^ 2 * ∏ i : Fin 3, (1 + x i) ≤
    loopU (n := 3) (fun i => (gQq.getD i (0, 0)).1) (fun i => (gQq.getD i (0, 0)).2) a b x ^ 2
  have h := hT (x 0 + x 1) (0) (x 2) (add_pos (hx 0) (hx 1)).le
    le_rfl (hx 2).le
  rw [loopU_eq_triU (p := x 0 + x 1) (q := 0) (r := x 2)
    (by simp [gQq, Fin.sum_univ_succ]; ring)
    (by simp [gQq, Fin.sum_univ_succ])
    (by simp [gQq, Fin.sum_univ_succ])]
  refine le_trans (le_of_eq ?_) (sq_two_one_one hm (hx 0).le (hx 1).le le_rfl (hx 2).le
    (U := triU a b (x 0 + x 1) (0) (x 2))
    (by simpa [mul_comm, mul_left_comm] using h.1)
    (by simpa [mul_comm, mul_left_comm] using h.2.1))
  simp only [Fin.prod_univ_three]; ring

theorem j2aPq_conv : VtxConv j2aPq := by
  refine vtxConv_of fun a b m hm hT (x : Fin 3 → ℝ) (hx : ∀ i : Fin 3, 0 < x i) => ?_
  change m ^ 2 * ∏ i : Fin 3, (1 + x i) ≤
    loopU (n := 3) (fun i => (j2aPq.getD i (0, 0)).1) (fun i => (j2aPq.getD i (0, 0)).2) a b x ^ 2
  have h := hT (x 0) (x 2) (x 1) (hx 0).le
    (hx 2).le (hx 1).le
  rw [loopU_eq_triU (p := x 0) (q := x 2) (r := x 1)
    (by simp [j2aPq, Fin.sum_univ_succ])
    (by simp [j2aPq, Fin.sum_univ_succ]; ring)
    (by simp [j2aPq, Fin.sum_univ_succ])]
  refine le_trans (le_of_eq ?_) (sq_two_one_one hm (hx 0).le le_rfl (hx 2).le (hx 1).le
    (U := triU a b (x 0) (x 2) (x 1))
    (by simpa [mul_comm, mul_left_comm] using h.1)
    (by simpa [mul_comm, mul_left_comm] using h.2.1))
  simp only [Fin.prod_univ_three]; ring

theorem j2bPq_conv : VtxConv j2bPq := by
  refine vtxConv_of fun a b m hm hT (x : Fin 2 → ℝ) (hx : ∀ i : Fin 2, 0 < x i) => ?_
  change m ^ 2 * ∏ i : Fin 2, (1 + x i) ≤
    loopU (n := 2) (fun i => (j2bPq.getD i (0, 0)).1) (fun i => (j2bPq.getD i (0, 0)).2) a b x ^ 2
  have h := hT (x 0) (0) (x 1) (hx 0).le
    le_rfl (hx 1).le
  rw [loopU_eq_triU (p := x 0) (q := 0) (r := x 1)
    (by simp [j2bPq, Fin.sum_univ_succ])
    (by simp [j2bPq, Fin.sum_univ_succ])
    (by simp [j2bPq, Fin.sum_univ_succ])]
  refine le_trans (le_of_eq ?_) (sq_two_one_one hm (hx 0).le le_rfl le_rfl (hx 1).le
    (U := triU a b (x 0) (0) (x 1))
    (by simpa [mul_comm, mul_left_comm] using h.1)
    (by simpa [mul_comm, mul_left_comm] using h.2.1))
  simp only [Fin.prod_univ_two]; ring

/-! ### Values -/

/-- The letter `C` over the block `q`: for `a, b > 0` and `s = d / 2 > 2` it is integrable against
`loopU ^ (-s)` over the electron parameters, and its integral is `k` times that of the value
numerator. The atoms are those of `vtxAtom`. -/
def VtxValue (q : List (ℤ × ℤ)) (C : LetterCert) (k : ℤ) : Prop :=
  ∀ a b s : ℝ, 0 < a → 0 < b → 2 < s →
    IntegrableOn (fun x => C.data.eval (fun i => vtxAtom q a b s i x) *
      loopU (vtxU q) (vtxV q) a b x ^ (-s)) (orth (Fin q.length)) ∧
    ∫ x in orth (Fin q.length), C.data.eval (fun i => vtxAtom q a b s i x) *
        loopU (vtxU q) (vtxV q) a b x ^ (-s) =
      k * ∫ x in orth (Fin q.length), C.value.eval (fun i => vtxAtom q a b s i x) *
        loopU (vtxU q) (vtxV q) a b x ^ (-s)

/-- A certificate that passes the check, over a block that converges, gives the value. -/
theorem vtxValue_of {q : List (ℤ × ℤ)} (hq : VtxConv q) {C : LetterCert} {k : ℤ}
    (h : C.check (vtxTable q) = true) (hn : C.kNum = [([], k)]) (hd : C.kDen = [([], 1)]) :
    VtxValue q C k := by
  intro a b s ha hb hs
  have hS := LetterCert.sound (vtxTable q) C (vtxBlock q a b s ha hb (hq a b s ha hb hs)) h
    (fun _ => 1) (mem_orth.2 fun _ => one_pos) (by rw [hd]; simp [Mono.eval_nil])
  refine ⟨hS.1, ?_⟩
  have h2 := hS.2
  rw [hn, hd] at h2
  simp only [CPoly.eval_cons, CPoly.eval_nil, Mono.eval_nil, Int.cast_one, mul_one, add_zero,
    div_one] at h2
  exact h2

/-- The value of the letter `P` of f3c. -/
theorem cPCert_value : VtxValue cPq cPCert 1 :=
  vtxValue_of cPq_conv cPCert_check rfl rfl

/-- The value of the letter `P` of f3a. -/
theorem aPCert_value : VtxValue aPq aPCert 1 :=
  vtxValue_of aPq_conv aPCert_check rfl rfl

/-- The value of the letter `Q` of f3a. -/
theorem aQCert_value : VtxValue aQq aQCert 1 :=
  vtxValue_of aQq_conv aQCert_check rfl rfl

/-- The value of the letter `P` of f3d. -/
theorem dPCert_value : VtxValue dPq dPCert 1 :=
  vtxValue_of dPq_conv dPCert_check rfl rfl

/-- The value of the letter `Q` of f3d. -/
theorem dQCert_value : VtxValue dQq dQCert 1 :=
  vtxValue_of dQq_conv dQCert_check rfl rfl

/-- The value of the letter `P` of f3b. -/
theorem bPCert_value : VtxValue bPq bPCert 2 :=
  vtxValue_of bPq_conv bPCert_check rfl rfl

/-- The value of the letter `P` of f3g. -/
theorem gPCert_value : VtxValue gPq gPCert 2 :=
  vtxValue_of gPq_conv gPCert_check rfl rfl

/-- The value of the letter `Q` of f3g. -/
theorem gQCert_value : VtxValue gQq gQCert 2 :=
  vtxValue_of gQq_conv gQCert_check rfl rfl

/-- The value of the letter `P` of `j₂` f2a. -/
theorem j2aPCert_value : VtxValue j2aPq j2aPCert 1 :=
  vtxValue_of j2aPq_conv j2aPCert_check rfl rfl

/-- The value of the letter `P` of `j₂` f2b. -/
theorem j2bPCert_value : VtxValue j2bPq j2bPCert 1 :=
  vtxValue_of j2bPq_conv j2bPCert_check rfl rfl

end QED.ThreeLoopE.Engine
