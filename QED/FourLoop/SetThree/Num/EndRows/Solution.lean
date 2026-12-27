/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.EndRows.Link
public import QED.FourLoop.SetThree.Num.EndRows.AtInfinity.Tests
public import QED.FourLoop.SetThree.Num.EndRows.AtZero.Tests
public import QED.Quadrature.EndIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The conditions at the two ends for an admitted solution

An admitted solution `F` of the limit system, with the integral `meanK g` as the function number
`50`, is a solution of the systems of `AtInfinity.cert` and `AtZero.cert` in the variable `x`.

`atInfinity_conditions` and `atZero_conditions`: the rows give conditions for the values at
`T = 40` and at `T = 3 / 8`, with an explicit error. They hold for the distance to any approximate
solution on `(0, 1]`. The matrix of the limit system enters only through `HasMatrix`.
-/

@[expose] public section

open Finset Filter Topology
open QED.TwoLoop.VPUnit (rho)
open QED.Quadrature (meanK hasDerivAt_meanK tendsto_meanK)
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.Quadrature.ComplexPanel (stairVal)
open QED.FourLoop.QuenchedLoop.Num.Red (mon pv_cons pv_nil)

namespace QED.FourLoop.SetThree.Num.EndRows

/-- **The matrix of `Q` is the one of `Final`.** -/
structure HasMatrix (Q : Reduction) : Prop where
  n : Q.n = 50
  i₀ : (Q.i₀ : ℕ) = 0
  A : ∀ (T : ℝ) (i j : Fin Q.n), Q.A T i j = (endSys 0).a T i j

theorem hasMatrix {S : SysData} (hn : S.n = 50) (h0 : (S.i₀ : ℕ) = 0) (hF : S.F = Final.fac)
    (hk : S.ak = Final.ak) (he : S.ae = Final.ae) (hm : ∀ i < 50, ∀ j < 50,
      (S.am.getD i []).getD j [] = (Final.am.getD i []).getD j []) : HasMatrix S.reduction :=
  ⟨hn, h0, fun T i j => (a_eq hn hF hk he hm 0 T i j).symm⟩

theorem _root_.QED.FourLoop.SetThree.Num.Final.IsFinal.hasMatrix {S : SysData}
    (h : Final.IsFinal S) : HasMatrix S.reduction :=
  EndRows.hasMatrix h.n h.i₀ h.F h.ak h.ae h.am

/-- The `50` functions and the integral. -/
noncomputable def allFun {n : ℕ} (F : ℝ → Fin n → ℝ) (g : ℝ → ℝ) (T : ℝ) (i : ℕ) : ℝ :=
  if h : i < n then F T ⟨i, h⟩ else meanK g T

theorem num_last : ∀ i < 50, num i 50 = [] := by decide +kernel

/-- The denominators have no zeros at the two ends. -/
theorem den_ne {T : ℝ} (hT : 0 < T) (h1 : T ≠ 1) (h2 : T ≠ 2) (h4 : T ≠ 4) (h16 : T ≠ 16) {i : ℕ}
    (hi : i ≤ 50) : ev (den i) T ≠ 0 := by
  rcases Nat.lt_or_eq_of_le hi with hi | rfl
  · rw [ev_den hi]
    have h5 : (Final.ak.getD i 0 : ℝ) ≠ 0 := by
      have : ∀ i < 50, Final.ak.getD i 0 ≠ 0 := by decide +kernel
      exact_mod_cast this i hi
    refine mul_ne_zero h5 ?_
    have key : ∀ e : List ℕ, mon Final.fac e 0 T ≠ 0 := by
      have p0 : ev [0, 1] T ≠ 0 := by simpa [ev_cons, ev_nil] using hT.ne'
      have p1 : ev [-1, 1] T ≠ 0 := by
        simp only [ev_cons, ev_nil]; push_cast
        exact fun h => h1 (by linarith)
      have p2 : ev [-2, 1] T ≠ 0 := by
        simp only [ev_cons, ev_nil]; push_cast
        exact fun h => h2 (by linarith)
      have p4 : ev [-4, 1] T ≠ 0 := by
        simp only [ev_cons, ev_nil]; push_cast
        exact fun h => h4 (by linarith)
      have p16 : ev [-16, 1] T ≠ 0 := by
        simp only [ev_cons, ev_nil]; push_cast
        exact fun h => h16 (by linarith)
      intro e
      rw [← ev_prodL]
      have hc : ∀ (f : List ℤ) (F : List (List (List ℤ))), ev f T ≠ 0 →
          (∀ e, ev (prodL F e) T ≠ 0) → ∀ e, ev (prodL ([f] :: F) e) T ≠ 0 := by
        intro f F hf hF e
        rcases e with _ | ⟨k, e⟩
        · exact hF []
        · rw [prodL_cons]
          exact mul_ne_zero (pow_ne_zero _ hf) (hF e)
      refine hc _ _ p0 (hc _ _ p1 (hc _ _ p2 (hc _ _ p4 (hc _ _ p16 fun e => ?_)))) e
      simp [prodL, ev_cons, ev_nil]
    exact key _
  · rw [ev_den_last]
    have := sub_ne_zero.2 h4
    positivity

variable {Q : Reduction} {w : ℝ → Fin Q.J → ℝ} {F : ℝ → Fin Q.n → ℝ} {g : ℝ → ℝ}

/-- The equations of the `50` functions, with the sum up to `N`. -/
theorem hasDerivAt_allFun (hQ : HasMatrix Q) (hF : Q.Admissible w F g) (h : ℕ) {T : ℝ} (hT : 0 < T)
    (hs : T ∉ Q.sing) {i : ℕ} (hi : i < 50) :
    HasDerivAt (fun T => allFun F g T i)
        (∑ l ∈ range 50, (endSys h).a T i l * allFun F g T l) T := by
  have hi' : i < Q.n := hQ.n ▸ hi
  have h1 := hasDerivAt_pi.1 (hF.deriv T hT hs) ⟨i, hi'⟩
  have e1 : (fun T => allFun F g T i) = fun T => F T ⟨i, hi'⟩ := by
    funext T
    rw [allFun, dite_eq_left_of_eq_true (eq_true hi')]
  rw [e1]
  refine h1.congr_deriv ?_
  rw [← hQ.n, sum_range]
  refine sum_congr rfl fun l _ => ?_
  rw [hQ.A, allFun, dite_eq_left_of_eq_true (eq_true l.2)]
  rfl

theorem allFun_first (hQ : HasMatrix Q) (hF : Q.Admissible w F g) {T : ℝ} (hT : 0 < T)
    (hs : T ∉ Q.sing) : allFun F g T 0 = g T := by
  have h0 : 0 < Q.n := by rw [hQ.n]; norm_num
  rw [← hF.first T hT hs, allFun, dite_eq_left_of_eq_true (eq_true h0)]
  congr 1
  exact Fin.ext hQ.i₀.symm

theorem allFun_last (hQ : HasMatrix Q) (T : ℝ) : allFun F g T 50 = meanK g T := by
  rw [allFun, dite_eq_right_of_eq_false (eq_false (by rw [hQ.n]; norm_num))]

/-- All `51` equations for `T > 4`. -/
theorem hasDerivAt_allFun_last (hQ : HasMatrix Q) (hF : Q.Admissible w F g) (h : ℕ) {T : ℝ}
    (hT : 4 < T) (hs : T ∉ Q.sing) {i : ℕ} (hi : i < 51) :
    HasDerivAt (fun T => allFun F g T i)
        (∑ l ∈ range 51, (endSys h).a T i l * allFun F g T l) T := by
  have hT0 : 0 < T := by linarith
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · refine (hasDerivAt_allFun hQ hF h hT0 hs hi).congr_deriv ?_
    have e1 : (endSys h).a T i 50 = 0 := by
      change ev (num i 50) T / _ = 0
      rw [num_last i hi, ev_nil, zero_div]
    rw [sum_range_succ _ 50, e1, zero_mul, add_zero]
  · have e1 : (fun T => allFun F g T 50) = meanK g := funext fun T => allFun_last hQ T
    rw [e1]
    refine (hasDerivAt_meanK (hF.continuousOn.mono fun x hx => hx.le) hT).congr_deriv ?_
    have e2 : ∀ l, (endSys h).a T 50 l = ev (num 50 l) T / (3 * (T * (T * (T - 4)))) := fun l => by
      rw [← ev_den_last]; rfl
    have e3 : ∑ l ∈ range 51, (endSys h).a T 50 l * allFun F g T l =
        (endSys h).a T 50 0 * allFun F g T 0 + (endSys h).a T 50 50 * allFun F g T 50 := by
      refine sum_eq_add_of_mem 0 50 (by simp) (by simp) (by norm_num) fun l _ hl => ?_
      have e4 : num 50 l = [] := by
        have h0 : Nat.beq l 0 = false := Bool.eq_false_iff.2
            fun h => hl.1 (Nat.eq_of_beq_eq_true h)
        have h1 : Nat.beq l 50 = false := Bool.eq_false_iff.2
            fun h => hl.2 (Nat.eq_of_beq_eq_true h)
        have h2 : num 50 l = cond (Nat.beq l 0) [-8, -2, 1] (cond (Nat.beq l 50) [0, -6] []) := rfl
        rw [h2, h0, h1]; rfl
      rw [e2, e4, ev_nil, zero_div, zero_mul]
    have e5 : num 50 0 = [-8, -2, 1] := rfl
    have e6 : num 50 50 = [0, -6] := rfl
    rw [e3, allFun_first hQ hF hT0 hs, allFun_last hQ, e2, e2, e5, e6]
    simp only [ev_cons, ev_nil]
    push_cast
    have h4 : T - 4 ≠ 0 := by linarith
    field_simp
    ring

/-! ### The variables -/

/-- The variable `T` near infinity. -/
noncomputable def tInf (x : ℝ) : ℝ := (32 + 8 * x) / x

/-- The variable `T` near `0`. -/
noncomputable def tZero (x : ℝ) : ℝ := 6 * x ^ 2 / (13 + 3 * x ^ 2)

theorem ev_inf (x : ℝ) : ev [32, 8] x / ev [0, 1] x = tInf x := by
  simp only [ev_cons, ev_nil, tInf]; push_cast; ring_nf

theorem ev_zero (x : ℝ) : ev [0, 0, 6] x / ev [13, 0, 3] x = tZero x := by
  simp only [ev_cons, ev_nil, tZero]; push_cast; ring_nf

theorem tInf_ge {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : 40 ≤ tInf x := by
  rw [tInf, le_div_iff₀ hx.1]; linarith [hx.2]

theorem tZero_mem {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : 0 < tZero x ∧ tZero x ≤ 3 / 8 := by
  have h := hx.1
  refine ⟨by rw [tZero]; positivity, ?_⟩
  rw [tZero, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pow_le_one₀ (n := 2) hx.1.le hx.2]

theorem tInf_one : tInf 1 = 40 := by norm_num [tInf]

theorem tZero_one : tZero 1 = 3 / 8 := by norm_num [tZero]

/-- The solution in the variable of `AtInfinity.cert`. -/
noncomputable def solInf {n : ℕ} (F : ℝ → Fin n → ℝ) (g : ℝ → ℝ) (x : ℝ) (i : ℕ) : ℝ :=
  x ^ (endSys 3).p i * allFun F g (tInf x) i

/-- The solution in the variable of `AtZero.cert`. -/
noncomputable def solZero {n : ℕ} (F : ℝ → Fin n → ℝ) (g : ℝ → ℝ) (x : ℝ) (i : ℕ) : ℝ :=
  x ^ (endSys 4).p i * allFun F g (tZero x) i

theorem solInf_one {n : ℕ} (F : ℝ → Fin n → ℝ) (g : ℝ → ℝ) (i : ℕ) :
    solInf F g 1 i = allFun F g 40 i := by rw [solInf, one_pow, one_mul, tInf_one]

theorem solZero_one {n : ℕ} (F : ℝ → Fin n → ℝ) (g : ℝ → ℝ) (i : ℕ) :
    solZero F g 1 i = allFun F g (3 / 8) i := by rw [solZero, one_pow, one_mul, tZero_one]

/-! ### Infinity -/

theorem hasDerivAt_solInf (hQ : HasMatrix Q) (hs : ∀ T ∈ Q.sing, T < 40) (hF : Q.Admissible w F g)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (i : Fin AtInfinity.cert.n) :
    HasDerivAt (fun x => solInf F g x i)
      (x⁻¹ * ∑ l : Fin AtInfinity.cert.n, AtInfinity.cert.A x i l * solInf F g x l) x := by
  have hT := tInf_ge hx
  have hR : ev [0, 1] x ≠ 0 := by simpa [ev_cons, ev_nil] using hx.1.ne'
  have h1 := AtInfinity.passed.hasDerivAt_of_link link_infinity
    (Y := fun T i => allFun F g T i) (r := fun _ _ => 0) hx hR (fun i => ?_) i ?_
  · simp only [ev_inf, mul_zero, add_zero] at h1
    exact h1
  · rw [ev_inf]
    exact den_ne (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Nat.le_of_lt_succ i.2)
  · rw [ev_inf, add_zero]
    refine (hasDerivAt_allFun_last hQ hF 3 (by linarith)
      (fun h => (hs _ h).not_ge hT) i.2).congr_deriv ?_
    exact sum_range (n := 51) fun l => (endSys 3).a (tInf x) i l * allFun F g (tInf x) l

theorem tendsto_tInf : Tendsto tInf (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  rw [tInf, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hx.le

theorem tendsto_solInf (hQ : HasMatrix Q) (hF : Q.Admissible w F g) :
    Tendsto (fun x => x ^ (-(AtInfinity.cert.h : ℤ)) *
      ∑ i : Fin AtInfinity.cert.n, (AtInfinity.cert.f.getD i 0 : ℝ) * solInf F g x i)
      (𝓝[>] 0) (𝓝 (∫ v in Set.Ioo (0 : ℝ) 1, rho v * g (4 / (1 - v ^ 2)))) := by
  refine ((tendsto_meanK hF.integrable).comp tendsto_tInf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  have h1 : ∑ i : Fin AtInfinity.cert.n, (AtInfinity.cert.f.getD i 0 : ℝ) * solInf F g x i =
      solInf F g x 50 := by
    refine (sum_range (n := 51) fun i =>
      (AtInfinity.cert.f.getD i 0 : ℝ) * solInf F g x i).symm.trans ?_
    have h2 : ∀ i < 50, AtInfinity.cert.f.getD i 0 = 0 := by decide +kernel
    have h3 : AtInfinity.cert.f.getD 50 0 = 1 := by decide +kernel
    rw [sum_range_succ, h3, sum_eq_zero fun i hi => by rw [h2 i (mem_range.1 hi)]; simp]
    simp
  have h4 : (endSys 3).p 50 = 3 := rfl
  have h5 : AtInfinity.cert.h = 3 := rfl
  rw [h1, solInf, h4, h5, allFun_last hQ, Function.comp_apply, zpow_neg, zpow_natCast,
    inv_mul_cancel_left₀ (by positivity)]

/-- **The conditions at infinity.** `V` is an approximate solution on `(0, 1]`. The rows of the
chains `0`, `1`, `2`, `3` give conditions for the distance of `V` from the admitted solution at
`T = 40`. For `k = 3` and `j = 0` the condition contains the integral. -/
theorem atInfinity_conditions (hQ : HasMatrix Q) (hs : ∀ T ∈ Q.sing, T < 40)
    (hF : Q.Admissible w F g) {V r : ℝ → Fin AtInfinity.cert.n → ℝ} {M ρ τ ζ : ℝ}
    (hV : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      HasDerivAt (fun x => V x i) (x⁻¹ * ∑ l, AtInfinity.cert.A x i l * V x l + r x i) x)
    (hr : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i, |r x i| ≤ AtInfinity.cert.w i * (ρ * x ^ (τ - 1)))
    (h1 : ∀ i : Fin AtInfinity.cert.n, |allFun F g 40 i - V 1 i| ≤ AtInfinity.cert.w i * M)
      (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hf : Tendsto (fun x => x ^ (-(AtInfinity.cert.h : ℤ)) *
      ∑ i : Fin AtInfinity.cert.n, (AtInfinity.cert.f.getD i 0 : ℝ) * V x i) (𝓝[>] 0) (𝓝 ζ))
    (hτ : 7 ≤ τ) {c : ℕ} (hc : c < 4) {j : ℕ} (hj : j < 6) :
    |∑ i : Fin AtInfinity.cert.n, (stairVal 1 (AtInfinity.cert.qs c j i) : ℝ) /
        (AtInfinity.cert.ch c).Δ * (allFun F g 40 i - V 1 i) -
      if (AtInfinity.cert.ch c).k = 3 ∧ j = 0 then
        (∫ v in Set.Ioo (0 : ℝ) 1, rho v * g (4 / (1 - v ^ 2))) - ζ else 0| ≤
      (M + ρ) / 2 ^ 15 + 2 ^ 82 * ρ := by
  have hk : ∀ c < 4, (AtInfinity.cert.ch c).k ≤ 3 := by decide +kernel
  have h2 := AtInfinity.passed.conditions_sub (U := fun x i => solInf F g x i)
    (fun x hx i => hasDerivAt_solInf hQ hs hF hx i) hV hr
    (fun i => by rw [solInf_one]; exact h1 i) hM hρ (tendsto_solInf hQ hF) hf
    (by have e1 : AtInfinity.cert.h = 3 := rfl
        have e2 : AtInfinity.cert.kk = 3 := rfl
        rw [e1, e2]; push_cast; linarith)
    ⟨c, hc.trans_le (by decide +kernel)⟩ (hk c hc) (AtInfinity.errors c hc) hj
  simp only [solInf_one] at h2
  exact h2

/-! ### Zero -/

theorem hasDerivAt_solZero (hQ : HasMatrix Q) (hs : ∀ T ∈ Q.sing, 3 / 8 < T)
    (hF : Q.Admissible w F g) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (i : Fin AtZero.cert.n) :
    HasDerivAt (fun x => solZero F g x i)
      (x⁻¹ * ∑ l : Fin AtZero.cert.n, AtZero.cert.A x i l * solZero F g x l) x := by
  obtain ⟨hT, hT1⟩ := tZero_mem hx
  have hR : ev [13, 0, 3] x ≠ 0 := by
    have : ev [13, 0, 3] x = 13 + 3 * x ^ 2 := by simp only [ev_cons, ev_nil]; push_cast; ring
    rw [this]; positivity
  have h1 := AtZero.passed.hasDerivAt_of_link link_zero
    (Y := fun T i => allFun F g T i) (r := fun _ _ => 0) hx hR (fun i => ?_) i ?_
  · simp only [ev_zero, mul_zero, add_zero] at h1
    exact h1
  · rw [ev_zero]
    exact den_ne hT (by linarith) (by linarith) (by linarith) (by linarith) i.2.le
  · rw [ev_zero, add_zero]
    refine (hasDerivAt_allFun hQ hF 4 hT (fun h => (hs _ h).not_ge hT1) i.2).congr_deriv ?_
    exact sum_range (n := 50) fun l => (endSys 4).a (tZero x) i l * allFun F g (tZero x) l

theorem tendsto_tZero : Tendsto tZero (𝓝[>] 0) (𝓝[≥] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : ContinuousAt tZero 0 := by
      unfold tZero
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h' := h.tendsto
    rw [show tZero 0 = 0 by norm_num [tZero]] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  · exact Eventually.of_forall fun x => by
      change 0 ≤ tZero x
      rw [tZero]; positivity

theorem tendsto_solZero (hQ : HasMatrix Q) (hs : ∀ T ∈ Q.sing, 3 / 8 < T)
    (hF : Q.Admissible w F g) : Tendsto (fun x => x ^ (-(AtZero.cert.h : ℤ)) *
      ∑ i : Fin AtZero.cert.n, (AtZero.cert.f.getD i 0 : ℝ) * solZero F g x i)
      (𝓝[>] 0) (𝓝 (3 * QED.ThreeLoop.a1SixSetE)) := by
  have h0 := (hF.continuousOn 0 Set.self_mem_Ici).tendsto.comp tendsto_tZero
  rw [hF.zero] at h0
  refine h0.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
  have hx0 : 0 < x := hx.1
  obtain ⟨hT, hT1⟩ := tZero_mem hx
  have h1 : ∑ i : Fin AtZero.cert.n, (AtZero.cert.f.getD i 0 : ℝ) * solZero F g x i =
      solZero F g x 0 := by
    refine (sum_range (n := 50) fun i =>
      (AtZero.cert.f.getD i 0 : ℝ) * solZero F g x i).symm.trans ?_
    have h2 : ∀ i < 50, i ≠ 0 → AtZero.cert.f.getD i 0 = 0 := by decide +kernel
    have h3 : AtZero.cert.f.getD 0 0 = 1 := by decide +kernel
    rw [sum_eq_single 0 (fun i hi h => by rw [h2 i (mem_range.1 hi) h]; simp)
      (fun h => absurd (mem_range.2 (by norm_num)) h), h3]
    simp
  have h4 : (endSys 4).p 0 = 4 := rfl
  have h5 : AtZero.cert.h = 4 := rfl
  rw [h1, solZero, h4, h5, allFun_first hQ hF hT (fun h => (hs _ h).not_ge hT1),
    Function.comp_apply, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (by positivity)]

/-- **The conditions at zero.** `V` is an approximate solution on `(0, 1]`. The rows of the chains
`0`, `1`, `2` give conditions for the distance of `V` from the admitted solution at `T = 3 / 8`.
For `k = 3` and `j = 0` the condition contains the value at `T = 0`. -/
theorem atZero_conditions (hQ : HasMatrix Q) (hs : ∀ T ∈ Q.sing, 3 / 8 < T)
    (hF : Q.Admissible w F g) {V r : ℝ → Fin AtZero.cert.n → ℝ} {M ρ τ ζ : ℝ}
    (hV : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      HasDerivAt (fun x => V x i) (x⁻¹ * ∑ l, AtZero.cert.A x i l * V x l + r x i) x)
    (hr : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i, |r x i| ≤ AtZero.cert.w i * (ρ * x ^ (τ - 1)))
    (h1 : ∀ i : Fin AtZero.cert.n, |allFun F g (3 / 8) i - V 1 i| ≤ AtZero.cert.w i * M)
      (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hf : Tendsto (fun x => x ^ (-(AtZero.cert.h : ℤ)) *
      ∑ i : Fin AtZero.cert.n, (AtZero.cert.f.getD i 0 : ℝ) * V x i) (𝓝[>] 0) (𝓝 ζ))
    (hτ : 8 ≤ τ) {c : ℕ} (hc : c < 3) {j : ℕ} (hj : j < 4) :
    |∑ i : Fin AtZero.cert.n, (stairVal 1 (AtZero.cert.qs c j i) : ℝ) /
        (AtZero.cert.ch c).Δ * (allFun F g (3 / 8) i - V 1 i) -
      if (AtZero.cert.ch c).k = 3 ∧ j = 0 then 3 * QED.ThreeLoop.a1SixSetE - ζ else 0| ≤
      (M + ρ) / 2 ^ 20 + 2 ^ 68 * ρ := by
  have hk : ∀ c < 3, (AtZero.cert.ch c).k ≤ 3 := by decide +kernel
  have h2 := AtZero.passed.conditions_sub (U := fun x i => solZero F g x i)
    (fun x hx i => hasDerivAt_solZero hQ hs hF hx i) hV hr
    (fun i => by rw [solZero_one]; exact h1 i) hM hρ (tendsto_solZero hQ hs hF) hf
    (by have e1 : AtZero.cert.h = 4 := rfl
        have e2 : AtZero.cert.kk = 3 := rfl
        rw [e1, e2]; push_cast; linarith)
    ⟨c, hc.trans_le (by decide +kernel)⟩ (hk c hc) (AtZero.errors c hc) hj
  simp only [solZero_one] at h2
  exact h2

end QED.FourLoop.SetThree.Num.EndRows
end
