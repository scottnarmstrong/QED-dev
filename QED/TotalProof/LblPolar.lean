/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.RegDecouple
public import QED.TotalProof.LeptonIntRho
import QED.Chain.ChainBLimit
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The one-loop vacuum polarization of heavy fermions

* `piHatTwo_le_mul_rpow`: `piHatTwo s ≤ 6 s^(1/8)`;
* `abs_piHatTwo_sub_le`: the logarithmic differences of `piHatTwo` satisfy the same bound;
* `pv_combination_le`: a bound of the two Pauli–Villars terms which is uniform in the function;
* `abs_pvPiHat_le`: the two Pauli–Villars terms of the vacuum polarization are
  `O((m²/M²)^(1/8) s^(1/8))` for regulator masses above `M`.
-/

@[expose] public section

open MeasureTheory Set
open QED.ThreeLoop (piHatTwo)
open QED.ChainProof.RegDecouple (pvC₁ pvC₂)

namespace QED.TotalProof.Lbl

/-! ### The Pauli–Villars terms -/

private theorem pv_ordered {m M₁ M₂ D : ℝ} {B : ℝ → ℝ} (hm : 0 < m) (h1 : m < M₁) (h12 : M₁ < M₂)
    (hb : |B M₁| ≤ D) (hl : |B M₂ - B M₁| ≤ D * Real.log (M₂ / M₁)) :
    |pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂| ≤ 2 * D := by
  have p1 : 0 < M₁ := hm.trans h1
  have p2 : 0 < M₂ := p1.trans h12
  have D0 : 0 ≤ D := (abs_nonneg _).trans hb
  have q : 0 < M₂ ^ 2 - M₁ ^ 2 := by nlinarith
  have hk : 0 ≤ (M₁ ^ 2 - m ^ 2) / (M₂ ^ 2 - M₁ ^ 2) := div_nonneg (by nlinarith) q.le
  have hlog : Real.log (M₂ / M₁) ≤ M₂ / M₁ - 1 := Real.log_le_sub_one_of_pos (div_pos p2 p1)
  -- the coefficient times the logarithm is bounded
  have hkl : (M₁ ^ 2 - m ^ 2) / (M₂ ^ 2 - M₁ ^ 2) * Real.log (M₂ / M₁) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hlog hk).trans ?_
    rw [div_sub_one p1.ne', div_mul_div_comm, div_le_one (mul_pos q p1)]
    nlinarith [mul_pos (sub_pos.2 h12) (sq_pos_of_pos hm), mul_pos (mul_pos p1 p2)
      (sub_pos.2 h12)]
  have e : pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂ =
      (M₁ ^ 2 - m ^ 2) / (M₂ ^ 2 - M₁ ^ 2) * (B M₂ - B M₁) - B M₁ := by
    unfold pvC₁ pvC₂
    rw [← neg_sub (M₂ ^ 2) (M₁ ^ 2), div_neg, div_neg]
    field_simp
    ring
  rw [e]
  calc _ ≤ |(M₁ ^ 2 - m ^ 2) / (M₂ ^ 2 - M₁ ^ 2) * (B M₂ - B M₁)| + |B M₁| := abs_sub _ _
    _ ≤ (M₁ ^ 2 - m ^ 2) / (M₂ ^ 2 - M₁ ^ 2) * (D * Real.log (M₂ / M₁)) + D := by
        rw [abs_mul, abs_of_nonneg hk]
        gcongr
    _ = D * ((M₁ ^ 2 - m ^ 2) / (M₂ ^ 2 - M₁ ^ 2) * Real.log (M₂ / M₁)) + D := by ring
    _ ≤ D * 1 + D := by gcongr
    _ = _ := by ring

/-- The two Pauli–Villars terms are bounded by twice a bound of the values and of the logarithmic
differences above the mass `R`. -/
theorem pv_combination_le {m R D : ℝ} {B : ℝ → ℝ} (hm : 0 < m) (hR : m ≤ R)
    (hb : ∀ M, R < M → |B M| ≤ D)
    (hl : ∀ a b, R < a → a < b → |B b - B a| ≤ D * Real.log (b / a)) {M₁ M₂ : ℝ} (h1 : R < M₁)
    (h2 : R < M₂) (hne : M₁ ≠ M₂) : |pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂| ≤ 2 * D := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact pv_ordered hm (hR.trans_lt h1) h (hb _ h1) (hl _ _ h1 h)
  · have e : pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂ =
        pvC₁ m M₂ M₁ * B M₂ + pvC₂ m M₂ M₁ * B M₁ := by
      unfold pvC₁ pvC₂
      rw [← neg_sub (M₁ ^ 2) (M₂ ^ 2), ← neg_sub (M₂ ^ 2) (m ^ 2), ← neg_sub (m ^ 2) (M₁ ^ 2),
        neg_div_neg_eq, neg_div_neg_eq]
      ring
    rw [e]
    exact pv_ordered hm (hR.trans_lt h2) h (hb _ h2) (hl _ _ h2 h)

/-! ### Power bounds of the vacuum polarization -/

private theorem frac_le_rpow {a : ℝ} (ha : 0 ≤ a) : a / (1 + a) ≤ a ^ (1 / 8 : ℝ) := by
  rcases le_total a 1 with h | h
  · refine (div_le_self ha (by linarith)).trans ?_
    rcases ha.eq_or_lt with rfl | h0
    · exact Real.rpow_nonneg le_rfl _
    · calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 h (by norm_num)
  · exact (div_le_one_of_le₀ (by linarith) (by linarith)).trans (Real.one_le_rpow h (by norm_num))

theorem piHatTwo_le_mul_rpow {s : ℝ} (hs : 0 ≤ s) : piHatTwo s ≤ 6 * s ^ (1 / 8 : ℝ) := by
  have h0 := LeptonInt.piHatTwo_le_log hs
  rcases le_total s 1 with h | h
  · have h1 : s ≤ s ^ (1 / 8 : ℝ) := by
      rcases hs.eq_or_lt with rfl | hs0
      · exact Real.rpow_nonneg le_rfl _
      · calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hs0 h (by norm_num)
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + s)
    linarith
  · have h1 := Real.log_le_rpow_div (x := 1 + s) (by linarith) (ε := 1 / 8) (by norm_num)
    have h2 : (1 + s) ^ (1 / 8 : ℝ) ≤ 2 * s ^ (1 / 8 : ℝ) := by
      calc (1 + s) ^ (1 / 8 : ℝ) ≤ (2 * s) ^ (1 / 8 : ℝ) := by gcongr; linarith
        _ = 2 ^ (1 / 8 : ℝ) * s ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hs
        _ ≤ 2 ^ (1 : ℝ) * s ^ (1 / 8 : ℝ) := by
            gcongr
            · norm_num
            · norm_num
        _ = _ := by rw [Real.rpow_one]
    have h3 : 0 ≤ s ^ (1 / 8 : ℝ) := by positivity
    linarith

/-- The logarithmic difference of `log (1 + ·)`. -/
private theorem log_sub_le {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    Real.log (1 + a) - Real.log (1 + b) ≤ a / (1 + a) * Real.log (a / b) := by
  have ha := hb.trans_le hab
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / (1 + a)) (w₂ := a / (1 + a))
    (p₁ := 1) (p₂ := b / a) (by positivity) (by positivity) zero_le_one (by positivity)
    (by field_simp)
  have e : 1 / (1 + a) * 1 + a / (1 + a) * (b / a) = (1 + b) / (1 + a) := by field_simp
  rw [Real.one_rpow, one_mul, e] at h
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_rpow (by positivity),
    Real.log_div (x := 1 + b) (by positivity) (by positivity)] at l
  have l2 : Real.log (b / a) = -Real.log (a / b) := by rw [← Real.log_inv, inv_div]
  rw [l2] at l
  linarith

private theorem continuousOn_int {s : ℝ} (hs : 0 ≤ s) : ContinuousOn
    (fun t : ℝ => t * (1 - t) * Real.log (1 + t * (1 - t) * s)) (uIcc 0 1) := by
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun t ht => ?_)
  rw [uIcc_of_le zero_le_one] at ht
  have := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) hs
  positivity

/-- The logarithmic differences of the vacuum polarization. -/
theorem abs_piHatTwo_sub_le {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    |piHatTwo a - piHatTwo b| ≤ a ^ (1 / 8 : ℝ) * Real.log (a / b) := by
  have ha := hb.trans_le hab
  have l0 : 0 ≤ Real.log (a / b) := Real.log_nonneg ((one_le_div hb).2 hab)
  have r0 : 0 ≤ a ^ (1 / 8 : ℝ) := by positivity
  rw [abs_of_nonneg (sub_nonneg.2 (LeptonInt.piHatTwo_mono hb.le hab))]
  unfold piHatTwo
  rw [← mul_sub, ← intervalIntegral.integral_sub (continuousOn_int ha.le).intervalIntegrable
    (continuousOn_int hb.le).intervalIntegrable]
  have hle : ∫ t in (0 : ℝ)..1, (t * (1 - t) * Real.log (1 + t * (1 - t) * a) -
      t * (1 - t) * Real.log (1 + t * (1 - t) * b)) ≤
      ∫ _t in (0 : ℝ)..1, 1 / 2 * (a ^ (1 / 8 : ℝ) * Real.log (a / b)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_int ha.le).sub (continuousOn_int hb.le)).intervalIntegrable
      intervalIntegrable_const fun t ht => ?_
    have w0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    have w1 : t * (1 - t) ≤ 1 / 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    rcases w0.eq_or_lt with h | h
    · rw [← h]
      simp only [zero_mul, sub_zero]
      positivity
    · have k := log_sub_le (mul_pos h hb) (mul_le_mul_of_nonneg_left hab h.le)
      rw [mul_div_mul_left _ _ h.ne'] at k
      have k2 := frac_le_rpow (mul_pos h ha).le
      have k3 : (t * (1 - t) * a) ^ (1 / 8 : ℝ) ≤ a ^ (1 / 8 : ℝ) := by
        gcongr
        exact mul_le_of_le_one_left ha.le (by linarith)
      rw [← mul_sub]
      calc _ ≤ t * (1 - t) * (a ^ (1 / 8 : ℝ) * Real.log (a / b)) := by
            gcongr
            exact k.trans (mul_le_mul_of_nonneg_right (k2.trans k3) l0)
        _ ≤ _ := by gcongr
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hle
  linarith

/-! ### Heavy fermions -/

theorem measurable_piHatTwo : Measurable piHatTwo := QED.Chain.ChainB.measurable_piHat

/-- The vacuum polarization of the two Pauli–Villars fermions of masses `M₁`, `M₂` at the squared
momentum `s`, in units of the electron mass `m`. -/
noncomputable def pvPiHat (m M₁ M₂ s : ℝ) : ℝ :=
  pvC₁ m M₁ M₂ * piHatTwo (m ^ 2 / M₁ ^ 2 * s) + pvC₂ m M₁ M₂ * piHatTwo (m ^ 2 / M₂ ^ 2 * s)

theorem measurable_pvPiHat (m M₁ M₂ : ℝ) : Measurable (pvPiHat m M₁ M₂) :=
  ((measurable_piHatTwo.comp (by fun_prop)).const_mul _).add
    ((measurable_piHatTwo.comp (by fun_prop)).const_mul _)

/-- **Decoupling of the vacuum polarization of the heavy fermions**, with a slowly growing
bound. -/
theorem abs_pvPiHat_le {m R : ℝ} (hm : 0 < m) (hR : m ≤ R) {M₁ M₂ : ℝ} (h1 : R < M₁)
    (h2 : R < M₂) (hne : M₁ ≠ M₂) {s : ℝ} (hs : 0 < s) :
    |pvPiHat m M₁ M₂ s| ≤ 12 * ((m ^ 2 / R ^ 2) ^ (1 / 8 : ℝ) * s ^ (1 / 8 : ℝ)) := by
  have R0 : 0 < R := hm.trans_le hR
  have hv : ∀ M, R < M → (m ^ 2 / M ^ 2 * s) ^ (1 / 8 : ℝ) ≤
      (m ^ 2 / R ^ 2) ^ (1 / 8 : ℝ) * s ^ (1 / 8 : ℝ) := fun M hM => by
    rw [← Real.mul_rpow (by positivity) hs.le]
    gcongr
  have h := pv_combination_le (B := fun M => piHatTwo (m ^ 2 / M ^ 2 * s))
    (D := 6 * ((m ^ 2 / R ^ 2) ^ (1 / 8 : ℝ) * s ^ (1 / 8 : ℝ))) hm hR
    (fun M hM => ?_) (fun a b ha hab => ?_) h1 h2 hne
  · unfold pvPiHat
    linarith
  · have M0 : 0 < M := R0.trans hM
    rw [abs_of_nonneg (LeptonInt.piHatTwo_nonneg (by positivity))]
    exact (piHatTwo_le_mul_rpow (by positivity)).trans
      (mul_le_mul_of_nonneg_left (hv M hM) (by norm_num))
  · have a0 : 0 < a := R0.trans ha
    have b0 : 0 < b := a0.trans hab
    have l0 : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div a0).2 hab.le)
    have k := abs_piHatTwo_sub_le (a := m ^ 2 / a ^ 2 * s) (b := m ^ 2 / b ^ 2 * s)
      (by positivity) (by gcongr)
    have e : m ^ 2 / a ^ 2 * s / (m ^ 2 / b ^ 2 * s) = (b / a) ^ 2 := by field_simp
    rw [e, Real.log_pow] at k
    rw [abs_sub_comm]
    refine k.trans ?_
    have := mul_le_mul_of_nonneg_right (hv a ha) l0
    have p : 0 ≤ (m ^ 2 / R ^ 2) ^ (1 / 8 : ℝ) * s ^ (1 / 8 : ℝ) * Real.log (b / a) := by
      positivity
    push_cast
    linarith

end QED.TotalProof.Lbl

end
