/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.EndRows.Solution
public import QED.FourLoop.SetThree.Num.EndRows.AtOne.Tests
public import QED.FourLoop.SetThree.Num.EndRows.AtSixteen.Tests
public import QED.FourLoop.SetThree.Num.CentreSystem
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The conditions at `T = 1` and `T = 16` for an admitted solution

An admitted solution of the limit system is meromorphic at `1` and `16`. So the solutions with a
logarithm at `1` and the solution with the exponent `3 / 2` at `16` do not occur in it. This gives
two linear conditions for the values at `T = 13 / 8` (`one_row_a`, `one_row_b`) and one condition
for the values at `T = 9` (`sixteen_row`), with an explicit error relative to the size of the
values. -/

@[expose] public section

open Finset Filter Topology Matrix
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.Quadrature.ComplexPanel (stairVal)
open QED.Quadrature.EndRow (Cert Single)

namespace QED.FourLoop.SetThree.Num.EndRows

/-- The integers of a row for the functions `0, 1, 2, ...`. The functions `0` and `50` do not
occur. -/
def rowInt (R : Single) : ℕ → ℤ := fun i =>
  Nat.rec 0 (fun k _ => stairVal 1 (R.q.getD k [])) i

theorem sum_rowInt (R : Single) (Y : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (n + 1), (rowInt R i : ℝ) * Y i =
    ∑ i ∈ range n, (stairVal 1 (R.q.getD i []) : ℝ) * Y (i + 1) := by
  have h : rowInt R 0 = 0 := rfl
  rw [sum_range_succ', h, Int.cast_zero, zero_mul, add_zero]
  rfl

variable {S : SysData} {w : ℝ → Fin S.reduction.J → ℝ} {F : ℝ → Fin S.reduction.n → ℝ} {g : ℝ → ℝ}

/-- The functions are the values of the continued solution at real points. -/
theorem continued_eq (h : Final.IsFinal S) {W : ℕ → ℂ → ℂ} (hW : Continued S F g W) {T : ℝ}
    (hT : 0 < T) (hs : T ∉ S.sing) {i : ℕ} (hi : i < 50) : W i T = allFun F g T i := by
  have hi' : i < S.reduction.n := by
    change i < S.n
    rw [h.n]; exact hi
  rw [allFun, dite_eq_left_of_eq_true (eq_true hi')]
  exact hW.eq T hT hs ⟨i, hi'⟩

/-- The equations of the functions `1, ..., 49`, without the function `0`. -/
theorem hasDerivAt_inner (h : Final.IsFinal S) (hF : S.reduction.Admissible w F g) {T : ℝ}
    (hT : 0 < T) (hs : T ∉ S.sing) {i : ℕ} (hi : i < 49) :
    HasDerivAt (fun T => allFun F g T (i + 1))
      (∑ l ∈ range 49, innerSys.a T i l * allFun F g T (l + 1)) T := by
  refine (hasDerivAt_allFun h.hasMatrix hF 0 hT hs (i := i + 1) (by omega)).congr_deriv ?_
  have h0 : ∀ i < 49, num (i + 1) 0 = [] := by decide +kernel
  have e : (endSys 0).a T (i + 1) 0 = 0 := by
    change ev (num (i + 1) 0) T / _ = 0
    rw [h0 i hi, ev_nil, zero_div]
  rw [sum_range_succ', e, zero_mul, add_zero]
  rfl

/-- **One row at an inner singular point** `pt l`, for the variable `x` with `T = pt l + ρ x`. -/
theorem inner_row (h : Final.IsFinal S) (hF : S.reduction.Admissible w F g) {C : Cert} {s β : ℕ}
    {R : Single} (hC : C.Passed s) (hn : C.n = 49) (hR : C.singleTest R β = true) {P Q : List ℤ}
    (hlink : C.linkAll P Q innerSys = true) {l : ℕ} (hl : Final.IsPoint l) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hx : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ev Q x ≠ 0 ∧ ev P x / ev Q x = Final.pt l + ρ * x ∧
      0 < Final.pt l + ρ * x ∧ (Final.pt l + ρ * x ≠ 1 ∧ Final.pt l + ρ * x ≠ 2 ∧
        Final.pt l + ρ * x ≠ 4 ∧ Final.pt l + ρ * x ≠ 16))
    (h0 : Odd R.h ∨ R.h = 0 ∧ ∀ v : Fin 49 → ℝ,
      (Final.numer l).map (Int.cast : ℤ → ℝ) *ᵥ v = 0 →
        ∑ i : Fin 49, (stairVal 0 (R.q.getD i []) : ℝ) * v i = 0) {M : ℝ}
    (h1 : ∀ i < 49, |allFun F g (Final.pt l + ρ) (i + 1)| ≤ (C.wt.getD i 0 : ℝ) / 2 ^ C.σ * M) :
    |∑ i ∈ range 50, (rowInt R i : ℝ) * allFun F g (Final.pt l + ρ) i| ≤ R.Δ / 2 ^ β * M := by
  have hsing : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (Final.pt l + ρ * x : ℝ) ∉ S.sing := by
    intro x hx'
    obtain ⟨-, -, -, k1, -, k4, k16⟩ := hx x hx'
    rw [h.sing]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨k1, k4, k16⟩
  obtain ⟨W, hW⟩ := Final.exists_meromorphic h hF
  obtain ⟨Y, hY, hYW, hY0⟩ := Final.exists_analytic h hW hl (ρ := (ρ : ℂ)) (by exact_mod_cast hρ)
  have hM : 0 ≤ M := by
    have k := (abs_nonneg _).trans (h1 0 (by norm_num))
    have k' := (hC.growth le_rfl zero_le_one ⟨0, by rw [hn]; norm_num⟩).1
    exact nonneg_of_mul_nonneg_right k k'
  have key := hC.single hR (U := fun x i => allFun F g (Final.pt l + ρ * x) (i + 1))
    (G := fun x i => (Y x (Fin.cast hn i)).re) (M := M) (fun x hx' i => ?_) (fun i => ?_) hM
    (fun i => ?_) ?_ ?_
  · have hΔ : (0 : ℝ) < R.Δ := by exact_mod_cast (QED.Quadrature.EndRow.Cert.singleInfo hR).1
    have e : ∑ i : Fin C.n, (stairVal 1 (R.q.getD i []) : ℝ) / R.Δ *
        allFun F g (Final.pt l + ρ * 1) (i + 1) =
          (∑ i ∈ range 50, (rowInt R i : ℝ) * allFun F g (Final.pt l + ρ) i) / R.Δ := by
      rw [sum_rowInt, mul_one, sum_div, ← hn, sum_range]
      exact sum_congr rfl fun i _ => by ring
    rw [e, abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ] at key
    refine key.trans_eq ?_
    ring
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hx x hx'
    have hi : (i : ℕ) < 49 := hn ▸ i.2
    have e1 := hC.hasDerivAt_of_link hlink (Y := fun T i => allFun F g T (i + 1))
      (r := fun _ _ => 0) hx' k1 (fun j => ?_) i ?_
    · have e2 : ∀ᶠ y in 𝓝 x, (fun x => x ^ innerSys.p i * allFun F g (ev P x / ev Q x) (i + 1)) y =
          allFun F g (Final.pt l + ρ * y) (i + 1) ∨ y ∉ Set.Ioc (0 : ℝ) 1 := by
        refine Eventually.of_forall fun y => ?_
        by_cases hy : y ∈ Set.Ioc (0 : ℝ) 1
        · left
          have e3 : innerSys.p i = 0 := rfl
          simp only [e3, pow_zero, one_mul, (hx y hy).2.1]
        · exact Or.inr hy
      have e4 : HasDerivAt (fun x : ℝ => (Final.pt l : ℝ) + ρ * x) ρ x := by
        simpa using ((hasDerivAt_id x).const_mul ρ).const_add (Final.pt l : ℝ)
      have e5 := (hasDerivAt_inner h hF k3 (hsing x hx') hi).comp x e4
      have e6 := e5.hasDerivWithinAt (s := Set.Iic x)
      have e7 : HasDerivWithinAt (fun x => allFun F g (Final.pt l + ρ * x) (i + 1)) _
          (Set.Iic x) x := (e1.hasDerivWithinAt (s := Set.Iic x)).congr_of_eventuallyEq
        (by
          filter_upwards [nhdsWithin_le_nhds e2, self_mem_nhdsWithin,
            nhdsWithin_le_nhds (lt_mem_nhds hx'.1)] with y hy hy1 hy2
          exact (hy.resolve_right fun hy3 => hy3 ⟨hy2, le_trans hy1 hx'.2⟩).symm)
        (by have := e2.self_of_nhds
            exact (this.resolve_right fun hy3 => hy3 hx').symm)
      have e8 := (uniqueDiffWithinAt_Iic x).eq_deriv _ e6 e7
      refine (e5.congr_deriv e8).congr_deriv ?_
      have e3 : ∀ i, innerSys.p i = 0 := fun _ => rfl
      simp only [e3, pow_zero, one_mul, mul_zero, add_zero, k2]
    · rw [k2]
      exact den_ne k3 k4 k5 k6 k7 (Nat.succ_le_of_lt (Nat.lt_succ_of_lt (hn ▸ j.2)))
    · rw [k2, add_zero]
      refine (hasDerivAt_inner h hF k3 (hsing x hx') hi).congr_deriv ?_
      rw [← hn, sum_range]
  · simp only [mul_one]
    exact h1 i (hn ▸ i.2)
  · have k : AnalyticAt ℂ (fun z => Y z (Fin.cast hn i)) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact analyticAt_pi_iff.1 hY (Fin.cast hn i)
    exact k.re_ofReal
  · have k : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx'
        have : (0 : ℝ) < x := hx'
        simpa using this.ne'
    filter_upwards [k.eventually hYW, Ioc_mem_nhdsGT one_pos] with x k1 hx' i
    have hi : (i : ℕ) < 49 := hn ▸ i.2
    have k2 := continued_eq h hW (hx x hx').2.2.1 (hsing x hx') (i := i + 1) (by omega)
    have k3 := k1 (Fin.cast hn i)
    push_cast at k2
    rw [k3]
    simp only [Fin.val_cast]
    rw [k2, Complex.ofReal_re]
  · refine h0.imp id fun h0 => ⟨h0.1, ?_⟩
    have k := h0.2 (fun i => (Y 0 i).re) (by
      funext j
      have k1 := congrArg Complex.re (congrFun hY0 j)
      simpa [mulVec, dotProduct, Complex.re_sum] using k1)
    refine Eq.trans ?_ k
    simp only [Complex.ofReal_zero]
    exact Fintype.sum_equiv (finCongr hn) _ _ fun i => rfl

/-! ### The three rows -/

/-- **The condition at `T = 16`**, for the values at `T = 9`. -/
theorem sixteen_row (h : Final.IsFinal S) (hF : S.reduction.Admissible w F g) {M : ℝ}
    (h1 : ∀ i < 49, |allFun F g 9 (i + 1)| ≤ (AtSixteen.cert.wt.getD i 0 : ℝ) / 2 ^ 40 * M) :
    |∑ i ∈ range 50, (rowInt AtSixteen.row i : ℝ) * allFun F g 9 i| ≤ 2 ^ 37 * M := by
  have e : ((Final.pt 4 : ℤ) : ℝ) + (-7) = 9 := by norm_num [Final.pt]
  have e' : ((Final.pt 4 : ℤ) : ℝ) = 16 := by norm_num [Final.pt]
  have key := inner_row h hF AtSixteen.passed rfl AtSixteen.row_test AtSixteen.link (l := 4)
    (by simp [Final.IsPoint]) (ρ := -7) (by norm_num) (fun x hx => ?_) (Or.inl (by decide))
      (M := M) (by rw [e]; exact h1)
  · rw [e] at key
    have e1 : ((AtSixteen.row.Δ : ℕ) : ℝ) / 2 ^ 279 = 2 ^ 37 := by
      have : AtSixteen.row.Δ = 2 ^ 37 * 2 ^ 279 := by decide +kernel
      rw [this, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_div_cancel_right₀ _ (by positivity)
    rwa [e1] at key
  · have h2 := hx.1
    have h3 := hx.2
    rw [e']
    simp only [ev_cons, ev_nil]
    push_cast
    refine ⟨by norm_num, by ring, by linarith, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

theorem sum_zero_of_numer {m g₁ g₂ : ℤ} {k : ℕ} {a : Fin 49 → ℤ} {j₁ j₂ : Fin 49} (hm : m ≠ 0)
    (h : ∀ i, m * a i = g₁ * Final.numer k j₁ i + g₂ * Final.numer k j₂ i) (v : Fin 49 → ℝ)
    (hv : (Final.numer k).map (Int.cast : ℤ → ℝ) *ᵥ v = 0) : ∑ i, (a i : ℝ) * v i = 0 := by
  have h1 := congrFun hv j₁
  have h2 := congrFun hv j₂
  simp only [mulVec, dotProduct, map_apply, Pi.zero_apply] at h1 h2
  have h3 : (m : ℝ) * ∑ i, (a i : ℝ) * v i = g₁ * ∑ i, (Final.numer k j₁ i : ℝ) * v i +
      g₂ * ∑ i, (Final.numer k j₂ i : ℝ) * v i := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h4 : (m : ℝ) * a i = g₁ * Final.numer k j₁ i + g₂ * Final.numer k j₂ i := by
      exact_mod_cast h i
    linear_combination v i * h4
  rw [h1, h2, mul_zero, mul_zero, add_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hm)

theorem one_point (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) : ev [8] x ≠ 0 ∧
    ev [8, 5] x / ev [8] x = Final.pt 1 + 5 / 8 * x ∧ 0 < Final.pt 1 + 5 / 8 * x ∧
      (Final.pt 1 + 5 / 8 * x ≠ 1 ∧ Final.pt 1 + 5 / 8 * x ≠ 2 ∧
        Final.pt 1 + 5 / 8 * x ≠ 4 ∧ Final.pt 1 + 5 / 8 * x ≠ 16) := by
  have h2 := hx.1
  have h3 := hx.2
  have e' : ((Final.pt 1 : ℤ) : ℝ) = 1 := by norm_num [Final.pt]
  rw [e']
  simp only [ev_cons, ev_nil]
  push_cast
  refine ⟨by norm_num, by ring, by linarith, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- **The first condition at `T = 1`**, for the values at `T = 13 / 8`. -/
theorem one_row_a (h : Final.IsFinal S) (hF : S.reduction.Admissible w F g) {M : ℝ}
    (h1 : ∀ i < 49, |allFun F g (13 / 8) (i + 1)| ≤ (AtOne.cert.wt.getD i 0 : ℝ) / 2 ^ 40 * M) :
    |∑ i ∈ range 50, (rowInt AtOne.rowA i : ℝ) * allFun F g (13 / 8) i| ≤
      2 ^ 33 * M := by
  have e : ((Final.pt 1 : ℤ) : ℝ) + 5 / 8 = 13 / 8 := by norm_num [Final.pt]
  have key := inner_row h hF AtOne.passed rfl AtOne.rowA_test AtOne.link (l := 1)
    (by simp [Final.IsPoint]) (ρ := 5 / 8) (by norm_num) one_point
      (Or.inr ⟨rfl, sum_zero_of_numer (by norm_num) AtOne.rowA_zero⟩) (M := M)
        (by rw [e]; exact h1)
  rw [e] at key
  have e1 : ((AtOne.rowA.Δ : ℕ) : ℝ) / 2 ^ 279 = 2 ^ 33 := by
    have : AtOne.rowA.Δ = 2 ^ 33 * 2 ^ 279 := by decide +kernel
    rw [this, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ _ (by positivity)
  rwa [e1] at key

/-- **The second condition at `T = 1`**, for the values at `T = 13 / 8`. -/
theorem one_row_b (h : Final.IsFinal S) (hF : S.reduction.Admissible w F g) {M : ℝ}
    (h1 : ∀ i < 49, |allFun F g (13 / 8) (i + 1)| ≤ (AtOne.cert.wt.getD i 0 : ℝ) / 2 ^ 40 * M) :
    |∑ i ∈ range 50, (rowInt AtOne.rowB i : ℝ) * allFun F g (13 / 8) i| ≤
      2 ^ 32 * M := by
  have e : ((Final.pt 1 : ℤ) : ℝ) + 5 / 8 = 13 / 8 := by norm_num [Final.pt]
  have key := inner_row h hF AtOne.passed rfl AtOne.rowB_test AtOne.link (l := 1)
    (by simp [Final.IsPoint]) (ρ := 5 / 8) (by norm_num) one_point
      (Or.inr ⟨rfl, sum_zero_of_numer (by norm_num) AtOne.rowB_zero⟩) (M := M)
        (by rw [e]; exact h1)
  rw [e] at key
  have e1 : ((AtOne.rowB.Δ : ℕ) : ℝ) / 2 ^ 280 = 2 ^ 32 := by
    have : AtOne.rowB.Δ = 2 ^ 32 * 2 ^ 280 := by decide +kernel
    rw [this, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ _ (by positivity)
  rwa [e1] at key

/-- The function `50` does not occur in the three rows. -/
theorem rowInt_last : rowInt AtSixteen.row 50 = 0 ∧ rowInt AtOne.rowA 50 = 0 ∧
    rowInt AtOne.rowB 50 = 0 := by decide +kernel

end QED.FourLoop.SetThree.Num.EndRows
end
