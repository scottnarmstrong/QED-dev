/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power counting along the rays of an ordered chart

This file is independent of the family. In a chart with the ordered chord parameters
`a₀ ≥ a₁ ≥ a₂` the logarithms `x r = log (a r)` are split into positive and negative parts.

* `ray_sum`: a sum `Σ P r (x r)⁺ + Σ N r (x r)⁻` is nonpositive if the partial sums of `P` from the
  left are negative (small momenta) and those of `N` from the right are positive (large momenta).
  A critical partial sum of `N` is allowed if the corresponding ratio of chords is controlled by a
  gain, which is recorded on the set `D`.
* `line_free`, `line_electron`, `line_damped`, `line_kill`: the integral over one line is controlled
  by its smallest chord; the exponent for large chords depends on the decay of the exponential.
* `pMaj`, `integrableOn_pMaj`: the majorant `∏ e, exp (-δ |log (α e)|) / α e` is integrable on the
  positive orthant.
-/

public section

open MeasureTheory Set

namespace QED.ThreeLoopE.SetEPC

/-! ### Ordered logarithms -/

/-- **Summation along the rays.** `p` and `n` are the positive and the negative parts of ordered
logarithms. The hypothesis on `N` has three cases: a ray with a gain (`D t`), a convergent ray, and
a critical ray whose length is bounded by the gain and by the largest chord. -/
theorem ray_sum {P N p n : Fin 3 → ℝ} {D : Fin 3 → Prop} [DecidablePred D]
    (p₂ : 0 ≤ p 2) (p₁ : p 2 ≤ p 1) (p₀ : p 1 ≤ p 0) (n₀ : n 0 ≤ 0) (n₁ : n 1 ≤ n 0)
    (n₂ : n 2 ≤ n 1) (P₀ : P 0 ≤ -1 / 4) (P₁ : P 0 + P 1 ≤ -1 / 4)
    (P₂ : P 0 + P 1 + P 2 ≤ -1 / 4)
    (hN : ∀ t, (D t ∧ 1 / 5 ≤ ![N 0 + N 1 + N 2, N 1 + N 2, N 2] t) ∨
      (¬D t ∧ 0 ≤ ![N 0 + N 1 + N 2, N 1 + N 2, N 2] t) ∨
      (¬D t ∧ -1 / 20 ≤ ![N 0 + N 1 + N 2, N 1 + N 2, N 2] t ∧
        ![-n 0, n 0 - n 1, n 1 - n 2] t ≤
          (∑ s, if D s then ![-n 0, n 0 - n 1, n 1 - n 2] s else 0) + p 0)) :
    ∑ r, P r * p r + ∑ r, N r * n r ≤ 0 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ![N 0 + N 1 + N 2, N 1 + N 2, N 2] := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ![-n 0, n 0 - n 1, n 1 - n 2] := ⟨_, rfl⟩
  rw [← hS, ← hw] at hN
  have w0 : ∀ t, 0 ≤ w t := by
    intro t; rw [hw]; fin_cases t <;> simp <;> linarith
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ s, if D s then w s else 0 := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by
    rw [hW]; exact Finset.sum_nonneg fun s _ => by split_ifs; exacts [w0 s, le_rfl]
  have p00 : 0 ≤ p 0 := p₂.trans (p₁.trans p₀)
  have key : ∀ t, -(S t * w t) ≤ -(1 / 5) * (if D t then w t else 0) + 1 / 20 * (W + p 0) := by
    intro t
    have h0 := w0 t
    rcases hN t with ⟨h, h1⟩ | ⟨h, h1⟩ | ⟨h, h1, h2⟩
    · rw [ite_eq_left h]; nlinarith
    · rw [ite_eq_right h]; nlinarith [mul_nonneg h1 h0]
    · rw [ite_eq_right h, ← hW] at *; nlinarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => key t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hW] at hsum
  have e1 : ∑ t, -(S t * w t) = ∑ r, N r * n r := by
    rw [hS, hw]; simp only [Fin.sum_univ_three, Matrix.cons_val]; ring
  rw [e1] at hsum
  have e2 : ∑ r, P r * p r = P 0 * (p 0 - p 1) + (P 0 + P 1) * (p 1 - p 2) +
      (P 0 + P 1 + P 2) * p 2 := by rw [Fin.sum_univ_three]; ring
  have e3 : ∑ _t : Fin 3, 1 / 20 * (W + p 0) = 3 / 20 * (W + p 0) := by
    rw [Fin.sum_univ_three]; ring
  rw [e3] at hsum
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_right P₀ (sub_nonneg.2 p₀),
    mul_le_mul_of_nonneg_right P₁ (sub_nonneg.2 p₁), mul_le_mul_of_nonneg_right P₂ p₂]

/-! ### One line -/

/-- A linear function is bounded by the exponential. -/
theorem lin_le_exp {c : ℝ} (hc : 0 < c) {n : ℝ} (hn : 0 ≤ n) :
    ∃ K, 0 ≤ K ∧ ∀ z : ℝ, n * z ≤ c * Real.exp z + K := by
  rcases hn.eq_or_lt with rfl | hn
  · exact ⟨0, le_rfl, fun z => by have := mul_pos hc (Real.exp_pos z); linarith⟩
  refine ⟨|n * (Real.log (n / c) - 1)|, abs_nonneg _, fun z => ?_⟩
  have h1 := Real.add_one_le_exp (z - Real.log (n / c))
  rw [Real.exp_sub, Real.exp_log (by positivity)] at h1
  have h2 : n * (z - Real.log (n / c) + 1) ≤ c * Real.exp z := by
    calc _ ≤ n * (Real.exp z / (n / c)) := by gcongr
      _ = _ := by field_simp
  linarith [le_abs_self (n * (Real.log (n / c) - 1))]

variable {ν δ c : ℝ}

/-- The common part: a small chord. -/
private theorem line_neg (hν : δ ≤ ν) {y l : ℝ} (h : y ≤ l) (hy : y ≤ 0) :
    ν * y + δ * |y| ≤ (ν - δ) * min l 0 := by
  rw [abs_of_nonpos hy]
  have : y ≤ min l 0 := le_min h hy
  nlinarith

/-- **A line without decay.** -/
theorem line_free (hδ : 0 ≤ δ) (hν : δ ≤ ν) {y l : ℝ} (h : y ≤ l) :
    ν * y + δ * |y| ≤ (ν + δ) * max l 0 + (ν - δ) * min l 0 := by
  rcases le_total y 0 with hy | hy
  · have := line_neg hν h hy
    have h2 : 0 ≤ (ν + δ) * max l 0 := mul_nonneg (by linarith) (le_max_right _ _)
    linarith
  · rw [abs_of_nonneg hy, max_eq_left (hy.trans h), min_eq_right (hy.trans h)]
    nlinarith

/-- **A line with the decay `exp (-c α² / a)`** of an electron outside the blocks. -/
theorem line_electron (hc : 0 < c) (hδ : 0 ≤ δ) (hν : δ ≤ ν) :
    ∃ K, 0 ≤ K ∧ ∀ y l : ℝ, y ≤ l → ν * y + δ * |y| - c * Real.exp (2 * y - l) ≤
      K + (ν / 2 + δ) * max l 0 + (ν - δ) * min l 0 := by
  obtain ⟨K, hK, b⟩ := lin_le_exp hc (n := ν / 2) (by linarith)
  refine ⟨K, hK, fun y l h => ?_⟩
  have e0 : 0 < c * Real.exp (2 * y - l) := by positivity
  rcases le_total y 0 with hy | hy
  · have := line_neg hν h hy
    have h2 : 0 ≤ (ν / 2 + δ) * max l 0 := mul_nonneg (by linarith) (le_max_right _ _)
    linarith
  · rw [abs_of_nonneg hy, max_eq_left (hy.trans h), min_eq_right (hy.trans h)]
    have := b (2 * y - l)
    nlinarith

/-- **A line with the decay `exp (-c α)`** of a photon inside a block. -/
theorem line_damped (hc : 0 < c) (hδ : 0 ≤ δ) (hν : δ ≤ ν) :
    ∃ K, 0 ≤ K ∧ ∀ y l : ℝ, y ≤ l → ν * y + δ * |y| - c * Real.exp y ≤
      K + δ * max l 0 + (ν - δ) * min l 0 := by
  obtain ⟨K, hK, b⟩ := lin_le_exp hc (n := ν) (hδ.trans hν)
  refine ⟨K, hK, fun y l h => ?_⟩
  have e0 : 0 < c * Real.exp y := by positivity
  rcases le_total y 0 with hy | hy
  · have := line_neg hν h hy
    have h2 : 0 ≤ δ * max l 0 := mul_nonneg hδ (le_max_right _ _)
    linarith
  · rw [abs_of_nonneg hy, max_eq_left (hy.trans h), min_eq_right (hy.trans h)]
    have := b y
    nlinarith

/-- **A chord on which the exponential decays**: every power of a large chord is controlled. -/
theorem line_kill (hc : 0 < c) (hδ : 0 ≤ δ) (hν : δ ≤ ν) :
    ∃ K, 0 ≤ K ∧ ∀ l : ℝ, ν * l + δ * |l| - c * Real.exp l ≤
      K + (-40 + δ) * max l 0 + (ν - δ) * min l 0 := by
  obtain ⟨K, hK, b⟩ := lin_le_exp hc (n := ν + 40) (by linarith)
  refine ⟨K, hK, fun l => ?_⟩
  have e0 : 0 < c * Real.exp l := by positivity
  rcases le_total l 0 with hy | hy
  · have := line_neg hν le_rfl hy
    rw [max_eq_right hy]; linarith
  · rw [abs_of_nonneg hy, max_eq_left hy, min_eq_right hy]
    have := b l
    nlinarith

/-! ### The majorant -/

/-- The factor of the majorant for one line. -/
@[expose] noncomputable def pMaj₁ (δ t : ℝ) : ℝ := Real.exp (-(δ * |Real.log t|)) / t

/-- **The majorant** on the parameters of the lines. -/
@[expose] noncomputable def pMaj {n : ℕ} (δ : ℝ) (α : Fin n → ℝ) : ℝ := ∏ e, pMaj₁ δ (α e)

theorem integrableOn_pMaj₁ (hδ : 0 < δ) : IntegrableOn (pMaj₁ δ) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun t : ℝ => t ^ (δ - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioc
    have hl := Real.log_nonpos ht.1.le ht.2
    simp only [pMaj₁]
    rw [abs_of_nonpos hl, Real.rpow_sub_one ht.1.ne', Real.rpow_def_of_pos ht.1]
    congr 2; ring
  · have h : IntegrableOn (fun t : ℝ => t ^ (-δ - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    have hl := Real.log_nonneg (le_of_lt ht)
    simp only [pMaj₁]
    rw [abs_of_nonneg hl, Real.rpow_sub_one ht0.ne', Real.rpow_def_of_pos ht0]
    congr 2; ring

/-- **The majorant is integrable on the positive orthant.** -/
theorem integrableOn_pMaj {n : ℕ} (hδ : 0 < δ) :
    IntegrableOn (pMaj δ) {α : Fin n → ℝ | ∀ i, 0 < α i} := by
  have e : {α : Fin n → ℝ | ∀ i, 0 < α i} = univ.pi fun _ => Ioi 0 := by ext; simp
  rw [e, IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun _ => integrableOn_pMaj₁ hδ

theorem pMaj_nonneg {n : ℕ} {α : Fin n → ℝ} (h : ∀ i, 0 < α i) : 0 ≤ pMaj δ α :=
  Finset.prod_nonneg fun i _ => div_nonneg (Real.exp_pos _).le (h i).le

end QED.ThreeLoopE.SetEPC
