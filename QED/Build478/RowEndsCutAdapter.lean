/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FeedEndpointSizes
public import QED.FourLoop.Passage.PathRowTests
public import QED.FourLoop.Passage.PathRowBounds
public import QED.FourLoop.Passage.RowEndTest
public import QED.FourLoop.Passage.RowTable
public import Mathlib.Analysis.Analytic.Polynomial

/-! # Using the short rational combinations in the endpoint test -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Filter Topology Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The value of a retained rational combination of the changed functions. -/
def cutValue {N : ℕ} (H : ℝ → Fin N → ℝ) (X : Further) (t : ℝ) : ℝ :=
  (∑ j : Fin N, evp (X.get j) t * H t j) / evp X.1 t

/-- The evaluation of a monomial given by its coefficient list. -/
theorem cutMonomial_eval (z : ℕ) (d : ℤ) (t : ℝ) :
    evp (List.replicate z 0 ++ [d]) t = (d : ℝ) * t ^ z := by
  induction z with
  | zero => simp [evp]
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append, evp_cons, ih, pow_succ]
    push_cast
    ring

/-- A short row with a nonzero monomial lead is its exact rational combination near zero. -/
theorem cutCombination {N z : ℕ} {d : ℤ} {X : Further} {H : ℝ → Fin N → ℝ}
    (h : X.1 = List.replicate z 0 ++ [d]) (hd : d ≠ 0) :
    IsCombination (𝓝[>] (0 : ℝ)) H (cutValue H X) X := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have hne : evp X.1 t ≠ 0 := by
    rw [h, cutMonomial_eval]
    exact mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero _ hp.ne')
  unfold cutValue
  field_simp

/-- A remainder of sufficient positive order preserves the rate of a further function. -/
theorem cutRate {f g : ℝ → ℝ} {p : ℤ} {M : ℕ} (hp : (p : ℝ) / 16 ≤ M)
    (hf : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t| ≤ K * t ^ ((p : ℝ) / 16))
    (hg : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |g t - f t| ≤ C * t ^ (M : ℝ)) :
    ∃ D : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |g t| ≤ D * t ^ ((p : ℝ) / 16) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨C, hC⟩ := hg
  refine ⟨|K| + |C|, ?_⟩
  filter_upwards [hK, hC, eventually_rpow_le_rpow hp, self_mem_nhdsWithin] with t ht hc hr h0
  have h0' : 0 < t := h0
  calc
    |g t| = |g t - f t + f t| := by rw [sub_add_cancel]
    _ ≤ |g t - f t| + |f t| := abs_add_le _ _
    _ ≤ |C| * t ^ (M : ℝ) + |K| * t ^ ((p : ℝ) / 16) := by
      exact add_le_add
        (hc.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg h0'.le _)))
        (ht.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg h0'.le _)))
    _ ≤ |C| * t ^ ((p : ℝ) / 16) + |K| * t ^ ((p : ℝ) / 16) :=
      add_le_add (mul_le_mul_of_nonneg_left hr (abs_nonneg C)) le_rfl
    _ = (|K| + |C|) * t ^ ((p : ℝ) / 16) := by ring

/-- Analytic coefficients of a Laurent remainder and bounded functions give the required error. -/
theorem cutRep_error {N s M : ℕ} {d : ℤ} {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ}
    {R : Fin N → ℝ[X]} {Xr : Further}
    (hlead : Xr.1 = List.replicate s 0 ++ [d]) (hd : d ≠ 0)
    (hrow : ∀ j t, (R j).eval t = evp (Xr.get j) t / (d : ℝ))
    (hrep : ∃ ρ : Fin N → ℝ → ℝ, (∀ j, AnalyticAt ℝ (ρ j) 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ s * Y t =
        ∑ j, ((R j).eval t + t ^ (s+M) * ρ j t) * H t j)
    (hH : ∃ B : Fin N → ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, |H t j| ≤ B j) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |cutValue H Xr t - Y t| ≤ C * t ^ (M : ℝ) := by
  obtain ⟨ρ, hρ, heq⟩ := hrep
  obtain ⟨B, hB⟩ := hH
  have hρb (j : Fin N) : ∀ᶠ t in 𝓝[>] (0 : ℝ), |ρ j t| ≤ |ρ j 0| + 1 := by
    have hc : Tendsto (fun t => |ρ j t|) (𝓝 0) (𝓝 |ρ j 0|) := (hρ j).continuousAt.abs
    exact ((hc.eventually (gt_mem_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds).mono
      fun _ ht => le_of_lt ht
  refine ⟨∑ j, (|ρ j 0| + 1) * B j, ?_⟩
  filter_upwards [heq, eventually_all.2 hρb, hB, self_mem_nhdsWithin] with t he hρt hHt ht
  have ht' : 0 < t := ht
  have hp : t ^ s ≠ 0 := pow_ne_zero _ ht'.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hcv : t ^ s * cutValue H Xr t = ∑ j, (R j).eval t * H t j := by
    unfold cutValue
    rw [hlead, cutMonomial_eval]
    calc
      _ = (∑ j : Fin N, evp (Xr.get j) t * H t j) / (d : ℝ) := by field_simp
      _ = _ := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [hrow]
        ring
  have hY : t ^ s * Y t = ∑ j, (R j).eval t * H t j +
      t ^ (s+M) * ∑ j, ρ j t * H t j := by
    rw [he]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have herr : Y t - cutValue H Xr t = t ^ M * ∑ j, ρ j t * H t j := by
    apply mul_left_cancel₀ hp
    rw [mul_sub, hY, hcv, pow_add]
    ring
  have hsum : |∑ j, ρ j t * H t j| ≤ ∑ j, (|ρ j 0| + 1) * B j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hρt j) (hHt j) (abs_nonneg _) (by positivity)
  calc
    |cutValue H Xr t - Y t| = |Y t - cutValue H Xr t| := abs_sub_comm _ _
    _ = t ^ M * |∑ j, ρ j t * H t j| := by
      rw [herr, abs_mul, abs_of_nonneg (pow_nonneg ht'.le _)]
    _ ≤ t ^ M * ∑ j, (|ρ j 0| + 1) * B j := mul_le_mul_of_nonneg_left hsum (pow_nonneg ht'.le _)
    _ = _ := by rw [Real.rpow_natCast, mul_comm]

end

end QED.FourLoop.GroupV.LegsGraded.Feed478
