/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.EndRows.SolConditions
public import QED.FourLoop.SetThree.Num.LimitMeromorphic
public import QED.FourLoop.SetThree.Num.PathRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The conditions at the two ends of the path for the continued solution

`Continued.eq_allFun`: on the real axis the continued functions are the `50` functions of the
admitted solution and the integral `meanK g`. `infinity_row` and `zero_row`: the conditions at
`T = 40` and at `T = 3 / 8` for the functions `3072 * W`, in the form that `NearCols.row` uses.
-/

@[expose] public section

open Finset Filter Topology
open QED.TwoLoop.VPUnit (rho)
open QED.Quadrature (meanK)
open QED.Quadrature.EndRow (Cert)
open QED.Quadrature.ComplexPanel (stairVal row_int)
open QED.FourLoop.SetThree.Num.EndRows QED.FourLoop.SetThree.Num.Final

namespace QED.FourLoop.SetThree.Num

variable {S : SysData} {w : ℝ → Fin S.reduction.J → ℝ} {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ}
  {W : ℕ → ℂ → ℂ}

/-- The last function at a real point `T > 4` is the integral `meanK g T`. -/
theorem Continued.eq_meanK (hW : Continued S F g W) {T : ℝ} (hT : 4 < T) :
    W S.n T = meanK g T := by
  have h0 : 0 < 1 - 4 / T := by rw [sub_pos, div_lt_one (by linarith)]; exact hT
  have h1 : 1 - 4 / T < 1 := by have : 0 < 4 / T := by positivity
                                linarith
  have hv : 0 < √(1 - 4 / T) := Real.sqrt_pos.2 h0
  have hs : √(1 - 4 / T) ^ 2 = 1 - 4 / T := Real.sq_sqrt h0.le
  have hv1 : √(1 - 4 / T) < 1 := by nlinarith
  have h := hW.integral _ hv hv1
  have e : 4 / (1 - √(1 - 4 / T) ^ 2) = T := by
    rw [hs, sub_sub_cancel, div_div_cancel₀ (by norm_num)]
  rw [e] at h
  apply Complex.ext
  · rw [Complex.ofReal_re, meanK, h, inv_mul_cancel_left₀ hv.ne']
  · rw [Complex.ofReal_im, hW.real T (by linarith)]

/-- The continued functions on the real axis. -/
theorem Continued.eq_allFun (hS : IsFinal S) (hW : Continued S F g W) {T : ℝ} (hT : 0 < T)
    (hs : T ∉ S.sing) {i : ℕ} (hi : i < 50 ∨ i < 51 ∧ 4 < T) : W i T = allFun F g T i := by
  by_cases h : i < S.n
  · rw [allFun, dif_pos h]
    exact hW.eq T hT hs ⟨i, h⟩
  · have hn := hS.n
    obtain rfl : i = S.n := by omega
    rw [allFun, dif_neg h]
    rcases hi with hi | hi
    · omega
    · exact hW.eq_meanK hi.2

/-- **The conditions at `T = 40`** in the form for the linear system: for the functions
`3072 * W`, their distance to the approximate solution and weights `u`. -/
theorem Continued.infinity_row (hS : IsFinal S) (hF : S.reduction.Admissible w F g)
    (hW : Continued S F g W) {c : ℕ} (hc : c < 4) {j : ℕ} (hj : j < 6) {u : ℕ → ℕ} {l : ℕ}
    (hu0 : 0 < u 0) (hu : ∀ i < 51, u i * 2 ^ AtInfinity.cert.σ ≤ l * AtInfinity.cert.wt.getD i 0)
    (hΔ : 0 < (AtInfinity.cert.ch c).Δ) (M : ℝ)
    (hM : ∀ i < 51, ‖3072 * W i 40 - (AtInfinity.solOnes.getD i 0 : ℤ) / 2 ^ 300‖ ≤ u i * M) :
    ‖∑ i ∈ range 51, (((stairVal 1 (AtInfinity.cert.qs c j i) : ℤ) / 2 ^ 0 : ℝ) : ℂ) *
        (3072 * W i 40 - (AtInfinity.solOnes.getD i 0 : ℤ) / 2 ^ 300) -
        ((3072 * (AtInfinity.cert.ch c).Δ * (if (AtInfinity.cert.ch c).k = 3 ∧ j = 0 then
          (∫ v in Set.Ioo (0 : ℝ) 1, rho v * g (4 / (1 - v ^ 2))) -
            AtInfinity.solLimit / (3072 * 2 ^ 300) else 0) : ℝ) : ℂ)‖ ≤
      (AtInfinity.cert.ch c).Δ * (l / 2 ^ 15) * M +
        3072 * (AtInfinity.cert.ch c).Δ * (1 / 2 ^ 288 / 2 ^ 15 + 2 ^ 82 * (1 / 2 ^ 288)) := by
  have hsing : ∀ T ∈ S.reduction.sing, T < 40 := by
    intro T hT
    have h1 : T ∈ S.sing := hT
    rw [hS.sing] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl <;> norm_num
  have h0 : (40 : ℝ) ∉ S.sing := fun h => lt_irrefl _ (hsing _ h)
  have eY (i : ℕ) (hi : i < 51) :
      3072 * W i 40 = ((3072 * allFun F g 40 i : ℝ) : ℂ) := by
    have := hW.eq_allFun hS (T := 40) (by norm_num) h0 (Or.inr ⟨hi, by norm_num⟩)
    push_cast at this ⊢
    rw [this]
  have eV (i : ℕ) : ((AtInfinity.solOnes.getD i 0 : ℤ) : ℂ) / 2 ^ 300 =
      ((3072 * valInf i : ℝ) : ℂ) := by
    rw [valInf]
    push_cast
    field_simp
  simp only [eV] at hM ⊢
  rw [sum_congr rfl fun i hi => by rw [eY i (mem_range.1 hi)]]
  refine row_int hΔ (n := 51) (q := fun i => stairVal 1 (AtInfinity.cert.qs c j i))
    (Y := fun i => allFun F g 40 i) (V := valInf) (w := fun i => u i) (ε := l / 2 ^ 15)
    (by norm_num) (by norm_num) (fun i => Nat.cast_nonneg _) (fun M hM h1 => ?_)
    (by exact_mod_cast hu0) M (fun i hi => by rw [← eY i hi]; exact hM i hi)
  have h2 := atInfinity_conditions_sol hS.hasMatrix hsing hF (M := l * M) (by positivity)
    (fun i => ?_) hc hj
  · refine le_trans (le_of_eq ?_) (h2.trans_eq (by ring))
    congr 2
  · refine (h1 i i.2).trans ?_
    have h4 : (u i : ℝ) * 2 ^ AtInfinity.cert.σ ≤ l * AtInfinity.cert.wt.getD i 0 := by
      exact_mod_cast hu i i.2
    have h5 : (u i : ℝ) ≤ AtInfinity.cert.w i * l := by
      rw [Cert.w, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (l : ℝ)]
      exact h4
    calc (u i : ℝ) * M ≤ AtInfinity.cert.w i * l * M := mul_le_mul_of_nonneg_right h5 hM
      _ = _ := mul_assoc _ _ _

/-- **The conditions at `T = 3 / 8`** in the form for the linear system: for the functions
`3072 * W`, their distance to the approximate solution and weights `u`. -/
theorem Continued.zero_row (hS : IsFinal S) (hF : S.reduction.Admissible w F g)
    (hW : Continued S F g W) {c : ℕ} (hc : c < 3) {j : ℕ} (hj : j < 4) {u : ℕ → ℕ} {l : ℕ}
    (hu0 : 0 < u 0) (hu : ∀ i < 50, u i * 2 ^ AtZero.cert.σ ≤ l * AtZero.cert.wt.getD i 0)
    (hΔ : 0 < (AtZero.cert.ch c).Δ) (M : ℝ)
    (hM : ∀ i < 50, ‖3072 * W i (3 / 8) - (AtZero.solOnes.getD i 0 : ℤ) / 2 ^ 300‖ ≤ u i * M) :
    ‖∑ i ∈ range 50, (((stairVal 1 (AtZero.cert.qs c j i) : ℤ) / 2 ^ 0 : ℝ) : ℂ) *
        (3072 * W i (3 / 8) - (AtZero.solOnes.getD i 0 : ℤ) / 2 ^ 300) -
        ((3072 * (AtZero.cert.ch c).Δ * (if (AtZero.cert.ch c).k = 3 ∧ j = 0 then
          3 * QED.ThreeLoop.a1SixSetE -
            AtZero.solLimit / (3072 * 2 ^ 300) else 0) : ℝ) : ℂ)‖ ≤
      (AtZero.cert.ch c).Δ * (l / 2 ^ 20) * M +
        3072 * (AtZero.cert.ch c).Δ * (1 / 2 ^ 289 / 2 ^ 20 + 2 ^ 68 * (1 / 2 ^ 289)) := by
  have hsing : ∀ T ∈ S.reduction.sing, 3 / 8 < T := by
    intro T hT
    have h1 : T ∈ S.sing := hT
    rw [hS.sing] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl <;> norm_num
  have h0 : (3 / 8 : ℝ) ∉ S.sing := fun h => lt_irrefl _ (hsing _ h)
  have eY (i : ℕ) (hi : i < 50) :
      3072 * W i (3 / 8) = ((3072 * allFun F g (3 / 8) i : ℝ) : ℂ) := by
    have := hW.eq_allFun hS (T := 3 / 8) (by norm_num) h0 (Or.inl hi)
    push_cast at this ⊢
    rw [this]
  have eV (i : ℕ) : ((AtZero.solOnes.getD i 0 : ℤ) : ℂ) / 2 ^ 300 =
      ((3072 * valZero i : ℝ) : ℂ) := by
    rw [valZero]
    push_cast
    field_simp
  simp only [eV] at hM ⊢
  rw [sum_congr rfl fun i hi => by rw [eY i (mem_range.1 hi)]]
  refine row_int hΔ (n := 50) (q := fun i => stairVal 1 (AtZero.cert.qs c j i))
    (Y := fun i => allFun F g (3 / 8) i) (V := valZero) (w := fun i => u i) (ε := l / 2 ^ 20)
    (by norm_num) (by norm_num) (fun i => Nat.cast_nonneg _) (fun M hM h1 => ?_)
    (by exact_mod_cast hu0) M (fun i hi => by rw [← eY i hi]; exact hM i hi)
  have h2 := atZero_conditions_sol hS.hasMatrix hsing hF (M := l * M) (by positivity)
    (fun i => ?_) hc hj
  · refine le_trans (le_of_eq ?_) (h2.trans_eq (by ring))
    congr 2
  · refine (h1 i i.2).trans ?_
    have h4 : (u i : ℝ) * 2 ^ AtZero.cert.σ ≤ l * AtZero.cert.wt.getD i 0 := by
      exact_mod_cast hu i i.2
    have h5 : (u i : ℝ) ≤ AtZero.cert.w i * l := by
      rw [Cert.w, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (l : ℝ)]
      exact h4
    calc (u i : ℝ) * M ≤ AtZero.cert.w i * l * M := mul_le_mul_of_nonneg_right h5 hM
      _ = _ := mul_assoc _ _ _

end QED.FourLoop.SetThree.Num
end
