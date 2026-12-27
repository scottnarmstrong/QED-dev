/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.WickModel.VacuumPolarizationEnergyFirst
import QED.Integration.LoopBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The energy integral of the electron bubble for large external momenta

`spatialG P ε k μ ν v` is the integral of the one-loop vacuum polarization integrand over the loop
energy, at the spatial loop momentum `v`. For fixed `ε > 0` it is at most
`C (1 + ‖k‖)⁶ (1 + ‖v‖)⁻⁴`, with one constant for all `k` and `v` (`exists_spatialG_le`). It is a
measurable function of `(k, v)` (`stronglyMeasurable_spatialG`).

The power `(1 + ‖v‖)⁻⁴` comes from the cancellations between the regulator masses. If `‖v‖` is large
compared with `‖k‖`, the Feynman mass term is at least `(1 + ‖v‖)² / 2`. Otherwise it is replaced by
`ε`, and the powers of `1 + ‖k‖` pay for the missing decay.
-/

@[expose] public section

open Matrix Complex Filter Topology MeasureTheory Set
open QED.OneLoop QED.Integration
open scoped Real

namespace QED.WickModel.VacuumPolarizationLimit

/-- The bracket of the closed form is at most quadratic in the two momenta together. -/
theorem exists_bracketA_le (P : Params) {ε : ℝ} (hε : 0 < ε) (μ ν : Fin 4) :
    ∃ C, 0 ≤ C ∧ ∀ (k : Fin 4 → ℝ), ∀ x ∈ Icc (0 : ℝ) 1, ∀ v : Fin 3 → ℝ,
      ‖bracketA P ε k μ ν x v‖ ≤ C * ((1 + ‖k‖) + (1 + ‖v‖)) ^ 2 := by
  refine ⟨|alpha μ ν| * (7 + P.mass 0 ^ 2 + ε) + 4 * (12 + P.mass 0 ^ 2), by positivity,
    fun k x hx v => ?_⟩
  set S := (1 + ‖k‖) + (1 + ‖v‖) with hS
  have hk := norm_nonneg k
  have hv := norm_nonneg v
  have hS1 : 1 ≤ S := by linarith
  have hS2 : 1 ≤ S ^ 2 := by nlinarith
  have hk4 (i : Fin 4) : |k i| ≤ ‖k‖ := abs_apply_le k i
  have hx4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hx0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
  have hd := abs_dot_le k k
  have hkS : ‖k‖ * ‖k‖ ≤ S ^ 2 := by nlinarith
  have hW : |SelfEnergyLimit.massW (P.mass 0) (P.mass 0) k x v| ≤ (7 + P.mass 0 ^ 2) * S ^ 2 := by
    have hs (i : Fin 3) : (v i + x * k i.succ) ^ 2 ≤ S ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;>
      · have h1 := abs_le.mp ((norm_le_pi_norm v i).trans_eq' (Real.norm_eq_abs _).symm)
        have h2 : |x * k i.succ| ≤ ‖k‖ := by
          rw [abs_mul, abs_of_nonneg hx.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (hk4 _)
        have h2 := abs_le.mp h2
        linarith [h1.1, h1.2, h2.1, h2.2]
    have e : SelfEnergyLimit.massW (P.mass 0) (P.mass 0) k x v =
        ∑ i : Fin 3, (v i + x * k i.succ) ^ 2 + (P.mass 0 ^ 2 +
          x * (1 - x) * Minkowski.dot k k) := by
      simp only [SelfEnergyLimit.massW, selfEnergyFeynmanMass]
      ring
    have h3 : ∑ i : Fin 3, (v i + x * k i.succ) ^ 2 ≤ 3 * S ^ 2 := by
      rw [Fin.sum_univ_three]
      linarith [hs 0, hs 1, hs 2]
    have h3' : 0 ≤ ∑ i : Fin 3, (v i + x * k i.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 : |x * (1 - x) * Minkowski.dot k k| ≤ S ^ 2 := by
      rw [abs_mul, abs_of_nonneg hx0]
      nlinarith [abs_nonneg (Minkowski.dot k k)]
    have h5 : P.mass 0 ^ 2 ≤ P.mass 0 ^ 2 * S ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hS2
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_right (abs_add_le _ _) _).trans ?_
    rw [abs_of_nonneg h3', abs_of_nonneg (sq_nonneg (P.mass 0))]
    nlinarith
  have hN : |numer (P.mass 0) k (Fin.cons (-(x * k 0)) v) μ ν| ≤
      4 * (12 + P.mass 0 ^ 2) * S ^ 2 := by
    set ℓ : Fin 4 → ℝ := Fin.cons (-(x * k 0)) v
    have hl : ‖ℓ‖ ≤ ‖k‖ + ‖v‖ := by
      refine (norm_finCons_le _ _).trans ?_
      have h1 := hk4 0
      have : |-(x * k 0)| ≤ |k 0| := by
        rw [abs_neg, abs_mul, abs_of_nonneg hx.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hx.2
      linarith
    have hl0 := norm_nonneg ℓ
    have hlk : ‖ℓ + k‖ ≤ 2 * S := (norm_add_le _ _).trans (by linarith)
    have hlk0 := norm_nonneg (ℓ + k)
    have hp : ‖ℓ + k‖ * ‖ℓ‖ ≤ 2 * S ^ 2 := by
      have := mul_le_mul hlk (show ‖ℓ‖ ≤ S by linarith) hl0 (by linarith)
      linarith [this, show 2 * S * S = 2 * S ^ 2 by ring]
    have e1 (a b : Fin 4) : |(ℓ + k) a * ℓ b| ≤ 2 * S ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_apply_le _ a) (abs_apply_le _ b) (abs_nonneg _) hlk0).trans hp
    have e2 : |(Minkowski.dot (ℓ + k) ℓ + P.mass 0 ^ 2) * Minkowski.metric μ ν| ≤
        (8 + P.mass 0 ^ 2) * S ^ 2 := by
      rw [abs_mul]
      have h1 : |Minkowski.dot (ℓ + k) ℓ + P.mass 0 ^ 2| ≤ (8 + P.mass 0 ^ 2) * S ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg (P.mass 0))]
        have := abs_dot_le (ℓ + k) ℓ
        have h5 : P.mass 0 ^ 2 ≤ P.mass 0 ^ 2 * S ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hS2
        linarith
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_metric_le μ ν)).trans h1
    unfold numer
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith [e1 μ ν, e1 ν μ]
  have hz : ‖-(SelfEnergyLimit.massW (P.mass 0) (P.mass 0) k x v : ℂ) + ε * I‖ ≤
      (7 + P.mass 0 ^ 2 + ε) * S ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith
  simp only [bracketA]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul,
    mul_assoc |alpha μ ν|]
  exact add_le_add (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) hN

/-- If the spatial loop momentum is large compared with the external momentum, the Feynman mass term
is at least half its square. -/
theorem half_sq_le_massW (M : ℝ) {k : Fin 4 → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {v : Fin 3 → ℝ} (h : 10 * (1 + ‖k‖) ≤ 1 + ‖v‖) :
    (1 + ‖v‖) ^ 2 / 2 ≤ SelfEnergyLimit.massW M M k x v := by
  have hk := norm_nonneg k
  have hx4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hx0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
  have hd := (abs_le.mp (abs_dot_le k k)).1
  obtain ⟨i, hi⟩ : ∃ i, |v i| = ‖v‖ := by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖
    refine ⟨i, le_antisymm (by simpa using norm_le_pi_norm v i) ?_⟩
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => by simpa using hi j
  have h1 : (1 + ‖v‖) * (4 / 5) ≤ |v i + x * k i.succ| := by
    have h2 : |x * k i.succ| ≤ ‖k‖ := by
      rw [abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (abs_apply_le _ _)
    have h3 := abs_sub_abs_le_abs_sub (v i) (-(x * k i.succ))
    rw [abs_neg, sub_neg_eq_add, hi] at h3
    linarith
  have h2 : ((1 + ‖v‖) * (4 / 5)) ^ 2 ≤ (v i + x * k i.succ) ^ 2 := by
    rw [← sq_abs (v i + _)]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (v i + x * k i.succ) ^ 2 ≤ ∑ i : Fin 3, (v i + x * k i.succ) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin 3 => (v i + x * k i.succ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 : -(1 + ‖k‖) ^ 2 ≤ x * (1 - x) * Minkowski.dot k k := by
    have : x * (1 - x) * -(4 * (‖k‖ * ‖k‖)) ≤ x * (1 - x) * Minkowski.dot k k :=
      mul_le_mul_of_nonneg_left hd hx0
    nlinarith [mul_nonneg hk hk]
  have h5 : (10 * (1 + ‖k‖)) ^ 2 ≤ (1 + ‖v‖) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have e : SelfEnergyLimit.massW M M k x v =
      ∑ i : Fin 3, (v i + x * k i.succ) ^ 2 + (M ^ 2 + x * (1 - x) * Minkowski.dot k k) := by
    simp only [SelfEnergyLimit.massW, selfEnergyFeynmanMass]
    ring
  rw [e]
  nlinarith [sq_nonneg M, sq_nonneg (1 + ‖v‖)]

/-- A half-integer power of a number `≥ ε` is at most the next integer power. -/
private theorem half_power {ε lam : ℝ} (hε : 0 < ε) (h : ε ≤ lam) (n : ℕ) {r : ℝ}
    (hr : r = n + 1 / 2) : lam ^ (-r) ≤ ε ^ (-(1 / 2 : ℝ)) * (lam ^ n)⁻¹ := by
  have hl : 0 < lam := hε.trans_le h
  rw [hr, neg_add, Real.rpow_add hl, Real.rpow_neg hl.le, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hε h (by norm_num)) (by positivity)

/-- The trade between powers of the two momenta: `K = 1 + ‖k‖` and `U = 1 + ‖v‖`. -/
private theorem trade {ε K U lam : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) (hU : 1 ≤ U) (h : ε ≤ lam)
    (hl : 10 * K ≤ U → U ^ 2 / 2 ≤ lam) :
    (K + U) ^ 2 * (lam ^ 3)⁻¹ ≤ (16 + 1210000 * (ε ^ 3)⁻¹) * (K ^ 6 * (U ^ 4)⁻¹) ∧
      (lam ^ 2)⁻¹ ≤ (4 + 10000 * (ε ^ 2)⁻¹) * (K ^ 6 * (U ^ 4)⁻¹) := by
  have hK0 : 0 < K := by linarith
  have hU0 : 0 < U := by linarith
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hl0 : 0 < lam := hε.trans_le h
  rcases le_or_gt (10 * K) U with hc | hc
  · have hl := hl hc
    have hp : 0 < U ^ 2 / 2 := by positivity
    constructor
    · calc (K + U) ^ 2 * (lam ^ 3)⁻¹ ≤ (2 * U ^ 2) * ((U ^ 2 / 2) ^ 3)⁻¹ := by
            gcongr
            nlinarith
        _ = 16 * (1 * (U ^ 4)⁻¹) := by field_simp; norm_num
        _ ≤ (16 + 1210000 * (ε ^ 3)⁻¹) * (K ^ 6 * (U ^ 4)⁻¹) := by
            gcongr
            exact le_add_of_nonneg_right (by positivity)
    · calc (lam ^ 2)⁻¹ ≤ ((U ^ 2 / 2) ^ 2)⁻¹ := by gcongr
        _ = 4 * (1 * (U ^ 4)⁻¹) := by field_simp; norm_num
        _ ≤ (4 + 10000 * (ε ^ 2)⁻¹) * (K ^ 6 * (U ^ 4)⁻¹) := by
            gcongr
            exact le_add_of_nonneg_right (by positivity)
  · have h4 : 1 ≤ 10000 * (K ^ 4 * (U ^ 4)⁻¹) := by
      have : U ^ 4 ≤ (10 * K) ^ 4 := pow_le_pow_left₀ hU0.le hc.le 4
      rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith [show (10 * K) ^ 4 = 10000 * K ^ 4 by ring]
    constructor
    · calc (K + U) ^ 2 * (lam ^ 3)⁻¹ ≤ (121 * K ^ 2) * (ε ^ 3)⁻¹ := by
            gcongr
            nlinarith
        _ ≤ (121 * K ^ 2) * (ε ^ 3)⁻¹ * (10000 * (K ^ 4 * (U ^ 4)⁻¹)) :=
            le_mul_of_one_le_right (by positivity) h4
        _ = (0 + 1210000 * (ε ^ 3)⁻¹) * (K ^ 6 * (U ^ 4)⁻¹) := by ring
        _ ≤ _ := by gcongr; norm_num
    · calc (lam ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ := by gcongr
        _ ≤ (ε ^ 2)⁻¹ * (10000 * (K ^ 4 * (U ^ 4)⁻¹)) :=
            le_mul_of_one_le_right (by positivity) h4
        _ = (0 + 10000 * (ε ^ 2)⁻¹) * (K ^ 4 * (U ^ 4)⁻¹) := by ring
        _ ≤ _ := by
            gcongr <;> norm_num

variable {P : Params}

theorem exists_timeSum_le (hm : 0 < P.m) (hM₁ : P.m < P.M₁) (hM₂ : P.m < P.M₂)
    (hPV₁ : 1 + P.c₁ + P.c₂ = 0) (hPV₂ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
    {ε : ℝ} (hε : 0 < ε) (μ ν : Fin 4) :
    ∃ C, 0 ≤ C ∧ ∀ (k : Fin 4 → ℝ), ∀ x ∈ Icc (0 : ℝ) 1, ∀ v : Fin 3 → ℝ,
      ‖timeSum P ε k μ ν x v‖ ≤ C * ((1 + ‖k‖) ^ 6 * ((1 + ‖v‖) ^ 4)⁻¹) := by
  obtain ⟨A, hA, ha⟩ := exists_bracketA_le P hε μ ν
  have hS₂ : 0 ≤ constS₂ P := Finset.sum_nonneg fun f _ => by positivity
  have hS₁ : 0 ≤ constS₁ P μ ν := Finset.sum_nonneg fun f _ =>
    mul_nonneg (abs_nonneg _) (sub_nonneg.2 (mass_sq_le hm hM₁ hM₂ f))
  set a := 3 / 2 * (3 / 2 + 1) * constS₂ P
  set b := 3 / 2 * constS₁ P μ ν
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  set s := ε ^ (-(1 / 2 : ℝ))
  have hs : 0 ≤ s := by positivity
  refine ⟨π / 2 * (A * (a * s) * (16 + 1210000 * (ε ^ 3)⁻¹) +
    b * s * (4 + 10000 * (ε ^ 2)⁻¹)), by positivity, fun k x hx v => ?_⟩
  set lam := max ε (SelfEnergyLimit.massW (P.mass 0) (P.mass 0) k x v)
  have hl : ε ≤ lam := le_max_left _ _
  have hl0 : 0 < lam := hε.trans_le hl
  obtain ⟨t₁, t₂⟩ := trade (K := 1 + ‖k‖) (U := 1 + ‖v‖) hε (by linarith [norm_nonneg k])
    (by linarith [norm_nonneg v]) hl
    fun h => (half_sq_le_massW (P.mass 0) hx h).trans (le_max_right _ _)
  set Y := (1 + ‖k‖) ^ 6 * ((1 + ‖v‖) ^ 4)⁻¹
  have h₁ := norm_sum_loopCoeff_cpow_le hm hM₁ hM₂ hPV₁ hPV₂ hε k x v
  have h₂ := norm_sum_loopCoeff_bracketB_cpow_le hm hM₁ hM₂ hPV₁ hPV₂ hε k μ ν x v
  have p₁ : lam ^ (-(3 / 2 + 2 : ℝ)) ≤ s * (lam ^ 3)⁻¹ := half_power hε hl 3 (by norm_num)
  have p₂ : lam ^ (-(3 / 2 + 1 : ℝ)) ≤ s * (lam ^ 2)⁻¹ := half_power hε hl 2 (by norm_num)
  have h₁ := h₁.trans (mul_le_mul_of_nonneg_left p₁ ha0)
  have h₂ := h₂.trans (mul_le_mul_of_nonneg_left p₂ hb0)
  rw [timeSum_eq, norm_mul]
  have hπ : ‖(π / 2 : ℂ)‖ = π / 2 := by
    rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hπ, mul_assoc (π / 2)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [norm_mul]
    calc _ ≤ (A * ((1 + ‖k‖) + (1 + ‖v‖)) ^ 2) * (a * (s * (lam ^ 3)⁻¹)) :=
          mul_le_mul (ha k x hx v) h₁ (norm_nonneg _) (by positivity)
      _ = A * (a * s) * (((1 + ‖k‖) + (1 + ‖v‖)) ^ 2 * (lam ^ 3)⁻¹) := by ring
      _ ≤ A * (a * s) * ((16 + 1210000 * (ε ^ 3)⁻¹) * Y) :=
          mul_le_mul_of_nonneg_left t₁ (by positivity)
      _ = _ := by ring
  · calc _ ≤ b * (s * (lam ^ 2)⁻¹) := h₂
      _ = b * s * (lam ^ 2)⁻¹ := by ring
      _ ≤ b * s * ((4 + 10000 * (ε ^ 2)⁻¹) * Y) := mul_le_mul_of_nonneg_left t₂ (by positivity)
      _ = _ := by ring

/-- **The energy integral of the bubble** decays like the fourth power of the spatial loop momentum,
and grows at most like the sixth power of the external momentum. -/
theorem exists_spatialG_le (hm : 0 < P.m) (hM₁ : P.m < P.M₁) (hM₂ : P.m < P.M₂)
    (hPV₁ : 1 + P.c₁ + P.c₂ = 0) (hPV₂ : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
    {ε : ℝ} (hε : 0 < ε) (μ ν : Fin 4) :
    ∃ C, 0 ≤ C ∧ ∀ (k : Fin 4 → ℝ) (v : Fin 3 → ℝ),
      ‖spatialG P ε k μ ν v‖ ≤ C * ((1 + ‖k‖) ^ 6 * ((1 + ‖v‖) ^ 4)⁻¹) := by
  obtain ⟨C, hC, h⟩ := exists_timeSum_le hm hM₁ hM₂ hPV₁ hPV₂ hε μ ν
  refine ⟨‖kappa P.e‖ * C, by positivity, fun k v => ?_⟩
  refine (norm_integral_le_of_norm_le_const ((ae_restrict_mem measurableSet_Ioc).mono
    fun x hx => ?_)).trans_eq (?_ : ‖kappa P.e‖ * (C * ((1 + ‖k‖) ^ 6 * ((1 + ‖v‖) ^ 4)⁻¹)) *
      (volume.restrict (Ioc (0 : ℝ) 1)).real univ = _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h k x (Ioc_subset_Icc_self hx) v) (norm_nonneg _)
  · simp only [measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero, max_eq_left,
      zero_le_one, mul_one, mul_assoc]

/-- The energy integral of the bubble is measurable in the two momenta together. -/
theorem stronglyMeasurable_spatialG {ε : ℝ} (hε : 0 < ε) (P : Params) (μ ν : Fin 4) :
    StronglyMeasurable fun q : (Fin 4 → ℝ) × (Fin 3 → ℝ) => spatialG P ε q.1 μ ν q.2 := by
  have hT (M : ℝ) : Continuous fun q : ((Fin 4 → ℝ) × (Fin 3 → ℝ)) × ℝ =>
      timeT M ε q.1.1 μ ν q.2 q.1.2 := by
    have hW : Continuous fun q : ((Fin 4 → ℝ) × (Fin 3 → ℝ)) × ℝ =>
        SelfEnergyLimit.massW M M q.1.1 q.2 q.1.2 := by
      simp only [SelfEnergyLimit.massW, selfEnergyFeynmanMass, Minkowski.dot, Fin.sum_univ_three]
      fun_prop
    have hX : Continuous fun q : ((Fin 4 → ℝ) × (Fin 3 → ℝ)) × ℝ =>
        (-(SelfEnergyLimit.massW M M q.1.1 q.2 q.1.2 : ℂ) + ε * I) := by fun_prop
    have h32 := hX.cpow (continuous_const (y := -(3 / 2 : ℂ)))
      (fun q => VertexLimit.mem_slitPlane_neg_add_mul_I hε _)
    have hℓ : Continuous fun q : ((Fin 4 → ℝ) × (Fin 3 → ℝ)) × ℝ =>
        (Fin.cons (-(q.2 * q.1.1 0)) q.1.2 : Fin 4 → ℝ) :=
      Continuous.finCons (A := fun _ : Fin 4 => ℝ) (by fun_prop) (by fun_prop)
    have hN : Continuous fun q : ((Fin 4 → ℝ) × (Fin 3 → ℝ)) × ℝ =>
        ((numer M q.1.1 (Fin.cons (-(q.2 * q.1.1 0)) q.1.2) μ ν : ℝ) : ℂ) := by
      refine continuous_ofReal.comp ?_
      unfold numer
      have hk : Continuous fun q : ((Fin 4 → ℝ) × (Fin 3 → ℝ)) × ℝ => q.1.1 := by fun_prop
      have hd := VertexLimit.continuous_dot_comp (hℓ.add hk) hℓ
      have hlk := hℓ.add hk
      have a1 := (continuous_apply μ).comp hℓ
      have a2 := (continuous_apply ν).comp hℓ
      have a3 := (continuous_apply μ).comp hlk
      have a4 := (continuous_apply ν).comp hlk
      exact continuous_const.mul (((a3.mul a2).add (a4.mul a1)).sub
        ((hd.add continuous_const).mul continuous_const))
    unfold timeT
    fun_prop
  have hc : Continuous fun q : ((Fin 4 → ℝ) × (Fin 3 → ℝ)) × ℝ =>
      kappa P.e * timeSum P ε q.1.1 μ ν q.2 q.1.2 := by
    unfold timeSum
    exact continuous_const.mul (continuous_finsetSum _ fun f _ => continuous_const.mul (hT _))
  exact hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))

end QED.WickModel.VacuumPolarizationLimit

end
