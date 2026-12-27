/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblySystem
public import QED.FourLoop.SetThree.Num.CentreRows
public import QED.FourLoop.SetThree.Num.LimitMeromorphic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Group III, decimals: the constant functions of the closed system

The functions `1` to `11` of the closed system have the derivative zero, so the continued functions
are constant on the half plane `Re T > 0`, also across the singular points `1`, `4` and `16`.

* `Continued.exists_const`: the statement for one function.
* `start_const`: the functions `1`, `3` and `6` are the start values at every point.
* `far_const`: `54 F₄ - 48 F₅ + F₇ = 0` at every point, from the limit at infinity.

The set `S` of the excluded points is any finite set. The start values are given only outside `S`,
which is enough for a constant function.
-/

@[expose] public section

open Filter Topology
open QED.Quadrature.ComplexPanel
open QED.Quadrature.ComplexPanel.P2 (cev)
open QED.FourLoop.QuenchedLoop.Num.Red (mon pv pv_cons pv_nil)

namespace QED.FourLoop.SetThree.Num

open QED.FourLoop.SetThree.Num.System (data startValue)

/-- The data of the closed system with the finite set `S` of excluded points. -/
noncomputable def dataOf (S : Finset ℝ) : SysData := { data with bad := S }

theorem isFinal_dataOf (S : Finset ℝ) : Final.IsFinal (dataOf S) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

/-! ### Functions with an empty row -/

namespace Final

theorem expo_two : ∀ i < 50, (ae.getD i []).getD 2 0 = 0 := by decide +kernel

/-- The denominators are not zero for `Re T > 0` outside the singular points. -/
theorem den_ne_zero {T : ℂ} (hT : 0 < T.re) (h1 : T ≠ 1) (h4 : T ≠ 4) (h16 : T ≠ 16) :
    ∀ i < 51, pev (sysRows.getD i ⟨[], []⟩).den T ≠ 0 := by
  intro i hi
  have h0 : T ≠ 0 := fun e => by simp [e] at hT
  by_cases h : i < 50
  · rw [sysRows_lt h, pev_rowOf, pev_fac]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, expo_two i h, pow_zero,
      mul_one, pt, List.getD_cons_zero, List.getD_cons_succ]
    push_cast
    refine mul_ne_zero (by exact_mod_cast ak_ne i h) (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_)
      ?_) ?_) <;> refine pow_ne_zero _ (sub_ne_zero.2 ?_) <;> assumption
  · rw [eq_fifty hi h, sysRows_last]
    simp only [pev, cev, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.foldr_cons, List.foldr_nil]
    have h4' : T - 4 ≠ 0 := sub_ne_zero.2 h4
    have e : ((3 : ℤ) + T * 0) * (((0 : ℤ) + T * ((1 : ℤ) + T * 0)) * (((0 : ℤ) + T * ((1 : ℤ) +
        T * 0)) * (((-4 : ℤ) + T * ((1 : ℤ) + T * 0)) * 1))) = 3 * (T * (T * (T - 4))) := by
      push_cast; ring
    rw [e]
    exact mul_ne_zero (by norm_num) (mul_ne_zero h0 (mul_ne_zero h0 h4'))

end Final

section
variable {S : SysData} {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ} {W : ℕ → ℂ → ℂ}

/-- A function with an empty row has the derivative zero. -/
theorem Continued.hasDerivAt_zero (hS : Final.IsFinal S) (hW : Continued S F g W) {i : ℕ}
    (hi : i < 50) (h0 : (Final.sysRows.getD i ⟨[], []⟩).ent = []) {T : ℂ} (hT : 0 < T.re)
    (h1 : T ≠ 1) (h4 : T ≠ 4) (h16 : T ≠ 16) : HasDerivAt (W i) 0 T := by
  have h2 := hW.deriv T hT (fun j hj => by
    rw [hS.n] at hj
    rw [Final.den_sysRows hS hj]
    exact Final.den_ne_zero hT h1 h4 h16 j hj) i (by rw [hS.n]; omega)
  rw [Final.rhs_sysRows hS (by omega), RowD.rhs, h0] at h2
  exact h2

/-- **A function with an empty row is constant**, also across the singular points. -/
theorem Continued.exists_const (hS : Final.IsFinal S) (hW : Continued S F g W) {i : ℕ}
    (hi : i < 50) (h0 : (Final.sysRows.getD i ⟨[], []⟩).ent = []) :
    ∃ c : ℂ, ∀ T : ℝ, 0 < T → T ∉ S.sing → W i T = c := by
  set U : Set ℂ := {T | 0 < T.re} ∩ {T | 0 < T.im} with hU
  have hO : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hC : Convex ℝ U := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
  have hd (T : ℂ) (hT : T ∈ U) : HasDerivAt (W i) 0 T := by
    have hne (r : ℝ) : T ≠ r := fun e => by
      have h1 : 0 < T.im := hT.2
      rw [e, Complex.ofReal_im] at h1
      exact lt_irrefl _ h1
    exact hW.hasDerivAt_zero hS hi h0 hT.1 (by exact_mod_cast hne 1) (by exact_mod_cast hne 4)
      (by exact_mod_cast hne 16)
  refine ⟨W i (1 + Complex.I), fun T hT hs => ?_⟩
  rw [hS.sing] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  have hc : ContinuousAt (W i) (T : ℂ) :=
    (hW.hasDerivAt_zero hS hi h0 (by simpa using hT) (by exact_mod_cast hs.1)
      (by exact_mod_cast hs.2.1) (by exact_mod_cast hs.2.2)).continuousAt
  have h1 : Tendsto (fun s : ℝ => (T : ℂ) + s * Complex.I) (𝓝[>] 0) (𝓝 T) := by
    have h2 : Continuous fun s : ℝ => (T : ℂ) + s * Complex.I := by fun_prop
    have h3 := h2.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hc.tendsto.comp h1) ((tendsto_const_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs'
  refine hO.is_const_of_deriv_eq_zero hC.isPreconnected
    (fun T hT => (hd T hT).differentiableAt.differentiableWithinAt) (fun T hT => (hd T hT).deriv)
    ⟨by simp, by simp⟩ ⟨by simpa using hT, by simpa using hs'⟩

end

/-! ### The start values and the row at infinity -/

theorem rows_empty : ∀ i ∈ [1, 3, 4, 5, 6, 7], (Final.sysRows.getD i ⟨[], []⟩).ent = [] := by
  decide +kernel

/-- The number of the function of a start row. -/
def startFun (j : ℕ) : ℕ := [1, 3, 6].getD j 0

theorem start_entry : ∀ j < 3, ∀ i < 50, (data.lm.getD j []).getD i [] =
    if i = startFun j then [[1]] else [] := by decide +kernel

theorem start_den : ∀ j < 3, data.lk.getD j 0 = 1 ∧ data.le.getD j [] = [] := by decide +kernel

theorem far_entry : ∀ i < 50, data.fm.getD i 0 =
    if i = 4 then 54 else if i = 5 then -48 else if i = 7 then 1 else 0 := by decide +kernel

/-- The sum of the row at infinity. -/
theorem far_sum (f : Fin 50 → ℝ) : ∑ i : Fin 50, ((data.fm.getD i 0 : ℚ) : ℝ) * f i =
    54 * f 4 - 48 * f 5 + f 7 := by
  have e1 (i : Fin 50) : ((data.fm.getD i 0 : ℚ) : ℝ) * f i =
      (if i = 4 then 54 * f i else 0) + (if i = 5 then -48 * f i else 0) +
        (if i = 7 then f i else 0) := by
    rw [far_entry i i.2]
    by_cases a : i = 4
    · subst a; norm_num
    by_cases b : i = 5
    · subst b; norm_num
    by_cases d : i = 7
    · subst d; norm_num
    have a' : (i : ℕ) ≠ 4 := fun h => a (Fin.ext h)
    have b' : (i : ℕ) ≠ 5 := fun h => b (Fin.ext h)
    have d' : (i : ℕ) ≠ 7 := fun h => d (Fin.ext h)
    simp [a, b, d, a', b', d']
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

variable {S : Finset ℝ} {F : ℝ → Fin (dataOf S).n → ℝ} {g : ℝ → ℝ} {W : ℕ → ℂ → ℂ}

theorem lt_fifty {i : ℕ} (h : i < 50) : i < (dataOf S).n := h

/-- The coefficients of a start row. -/
theorem start_coeff (T : ℝ) (j : Fin 3) (i : Fin 50) :
    (system S).ℓ₀ T j i = if (i : ℕ) = startFun j then 1 else 0 := by
  obtain ⟨h1, h2⟩ := start_den j j.2
  change pv ((data.lm.getD j []).getD i []) (4 - 4) T /
    data.den (data.lk.getD j 0) (data.le.getD j []) 4 T = _
  rw [h1, h2, System.den_one, div_one, start_entry j j.2 i i.2]
  split_ifs
  · simp [pv_cons, pv_nil, QED.Quadrature.ListPoly.ev_cons, QED.Quadrature.ListPoly.ev_nil]
  · exact pv_nil _ _

/-- A positive number outside two finite sets. -/
theorem exists_outside (A B : Finset ℝ) : ∃ T : ℝ, 0 < T ∧ T ∉ A ∧ T ∉ B := by
  obtain ⟨T, h1, h2⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset (A ∪ B)
  rw [Finset.mem_union, not_or] at h2
  exact ⟨T, h1, h2⟩

/-- **The functions `1`, `3` and `6` are the start values.** -/
theorem start_const (hF : (system S).Admissible startValue F g) (hW : Continued (dataOf S) F g W)
    (j : Fin 3) {T : ℝ} (hT : 0 < T) (hs : T ∉ (dataOf S).sing) :
    W (startFun j) T = (startValue T j : ℝ) := by
  have hi : startFun j < 50 ∧ startFun j ∈ [1, 3, 4, 5, 6, 7] := by fin_cases j <;> decide
  obtain ⟨c, hc⟩ := hW.exists_const (isFinal_dataOf S) hi.1 (rows_empty _ hi.2)
  obtain ⟨T', h0, h1, h2⟩ := exists_outside (dataOf S).sing S
  have h3 := hF.start j T' h0 h2
  have h4 : ∑ i : Fin 50, (system S).ℓ₀ T' j i * F T' i = F T' ⟨startFun j, hi.1⟩ := by
    rw [Finset.sum_eq_single ⟨startFun j, hi.1⟩ (fun i _ hne => ?_)
      fun h => absurd (Finset.mem_univ _) h]
    · rw [start_coeff, ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
      rfl
    · have : (i : ℕ) ≠ startFun j := fun h => hne (Fin.ext h)
      rw [start_coeff, ite_eq_right this, zero_mul]
  have h5 : F T' ⟨startFun j, hi.1⟩ = startValue T' j := h4.symm.trans h3
  have h6 := hW.eq T' h0 h1 ⟨startFun j, hi.1⟩
  rw [hc T hT hs, ← hc T' h0 h1]
  exact h6.trans (by rw [h5]; rfl)

/-- **The row at infinity is zero at every point.** -/
theorem far_const (hF : (system S).Admissible startValue F g) (hW : Continued (dataOf S) F g W)
    {T : ℝ} (hT : 0 < T) (hs : T ∉ (dataOf S).sing) : 54 * W 4 T - 48 * W 5 T + W 7 T = 0 := by
  have hc (i : ℕ) (hi : i ∈ [1, 3, 4, 5, 6, 7]) (hi' : i < 50) :=
    hW.exists_const (isFinal_dataOf S) hi' (rows_empty i hi)
  obtain ⟨c4, h4⟩ := hc 4 (by decide) (by norm_num)
  obtain ⟨c5, h5⟩ := hc 5 (by decide) (by norm_num)
  obtain ⟨c7, h7⟩ := hc 7 (by decide) (by norm_num)
  have h1 : Tendsto (fun T => ((∑ i, (system S).far i * F T i : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hF.far
    rwa [Complex.ofReal_zero] at h
  have h2 : ∀ᶠ T : ℝ in atTop, (54 * c4 - 48 * c5 + c7 : ℂ) =
      ((∑ i, (system S).far i * F T i : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop 16] with T hT
    have h0 : 0 < T := by linarith
    have hs : T ∉ (dataOf S).sing := by
      change T ∉ ({1, 4, 16} : Finset ℝ)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by linarith, by linarith, by linarith⟩
    have e : ∑ i : Fin 50, (system S).far i * F T i =
        54 * F T ⟨4, lt_fifty (by norm_num)⟩ - 48 * F T ⟨5, lt_fifty (by norm_num)⟩ +
          F T ⟨7, lt_fifty (by norm_num)⟩ := far_sum fun i => F T i
    have e4 := hW.eq T h0 hs ⟨4, lt_fifty (by norm_num)⟩
    have e5 := hW.eq T h0 hs ⟨5, lt_fifty (by norm_num)⟩
    have e7 := hW.eq T h0 hs ⟨7, lt_fifty (by norm_num)⟩
    simp only at e4 e5 e7
    refine Eq.trans ?_ (congrArg _ e).symm
    rw [← h4 T h0 hs, ← h5 T h0 hs, ← h7 T h0 hs, e4, e5, e7]
    push_cast; ring
  rw [h4 T hT hs, h5 T hT hs, h7 T hT hs]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' h2) h1

end QED.FourLoop.SetThree.Num
end
