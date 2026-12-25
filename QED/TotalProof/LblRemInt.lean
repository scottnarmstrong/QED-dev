/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemDom
public import QED.TotalProof.LblRemNum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Absolute convergence of the light-by-light integral

* `integrableOn_kernel_mul_loopInt`, `integrableOn_leadKernel_mul_loopInt`: each of the twelve
  terms, with the exact or the leading electron kernel, is integrable on `domain ×ˢ feynTri`, that is, in
  the momenta and the Feynman variables together;
* `integrableOn_lblMaster`, `integrableOn_lblLead`: the integrands of `lblMaster m` and `lblLead`
  are integrable on `domain`.

Both kernels are `m²` or `1` times the same polynomial over `Q₃²`, so one bound serves for both.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### The numerators are bounded homogeneous polynomials -/

/-- Half the degree of the numerators in the momenta. -/
def halfDeg : Fin 12 → ℕ := ![1, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2, 2]

theorem numer_smul (A B z w t Q₁ Q₂ r : ℝ) (i : Fin 12) :
    numer A B z w t (r * Q₁) (r * Q₂) i = (r ^ 2) ^ halfDeg i * numer A B z w t Q₁ Q₂ i := by
  fin_cases i
  · change num1 _ _ _ _ _ _ _ = (r ^ 2) ^ 1 * num1 _ _ _ _ _ _ _; unfold num1; ring
  · change num2 _ _ _ _ _ _ _ = (r ^ 2) ^ 1 * num2 _ _ _ _ _ _ _; unfold num2; ring
  · change num3 _ _ _ _ _ _ _ = (r ^ 2) ^ 1 * num3 _ _ _ _ _ _ _; unfold num3; ring
  · change num4 _ _ _ _ _ _ _ = (r ^ 2) ^ 1 * num4 _ _ _ _ _ _ _; unfold num4; ring
  · change num5 _ _ _ _ _ _ _ = (r ^ 2) ^ 2 * num5 _ _ _ _ _ _ _; unfold num5; ring
  · change num6 _ _ _ _ _ _ _ = (r ^ 2) ^ 2 * num6 _ _ _ _ _ _ _; unfold num6; ring
  · change num7 _ _ _ _ _ _ _ = (r ^ 2) ^ 2 * num7 _ _ _ _ _ _ _; unfold num7; ring
  · change num8 _ _ _ _ _ _ _ = (r ^ 2) ^ 2 * num8 _ _ _ _ _ _ _; unfold num8; ring
  · change num9 _ _ _ _ _ _ _ = (r ^ 2) ^ 1 * num9 _ _ _ _ _ _ _; unfold num9; ring
  · change num10 _ _ _ _ _ _ _ = (r ^ 2) ^ 2 * num10 _ _ _ _ _ _ _; unfold num10; ring
  · change num11 _ _ _ _ _ _ _ = (r ^ 2) ^ 2 * num11 _ _ _ _ _ _ _; unfold num11; ring
  · change num12 _ _ _ _ _ _ _ = (r ^ 2) ^ 2 * num12 _ _ _ _ _ _ _; unfold num12; ring

theorem continuous_numer (i : Fin 12) :
    Continuous fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      numer v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2 i := by
  fin_cases i
  · change Continuous fun _ => num1 _ _ _ _ _ _ _; unfold num1; fun_prop
  · change Continuous fun _ => num2 _ _ _ _ _ _ _; unfold num2; fun_prop
  · change Continuous fun _ => num3 _ _ _ _ _ _ _; unfold num3; fun_prop
  · change Continuous fun _ => num4 _ _ _ _ _ _ _; unfold num4; fun_prop
  · change Continuous fun _ => num5 _ _ _ _ _ _ _; unfold num5; fun_prop
  · change Continuous fun _ => num6 _ _ _ _ _ _ _; unfold num6; fun_prop
  · change Continuous fun _ => num7 _ _ _ _ _ _ _; unfold num7; fun_prop
  · change Continuous fun _ => num8 _ _ _ _ _ _ _; unfold num8; fun_prop
  · change Continuous fun _ => num9 _ _ _ _ _ _ _; unfold num9; fun_prop
  · change Continuous fun _ => num10 _ _ _ _ _ _ _; unfold num10; fun_prop
  · change Continuous fun _ => num11 _ _ _ _ _ _ _; unfold num11; fun_prop
  · change Continuous fun _ => num12 _ _ _ _ _ _ _; unfold num12; fun_prop

/-- A bound of the numerators that is uniform in the mass. -/
theorem exists_numer_bound (i : Fin 12) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A B z w t Q₁ Q₂ : ℝ,
    A ∈ Icc (0 : ℝ) 1 → B ∈ Icc (0 : ℝ) 1 → z ∈ Icc (0 : ℝ) 1 → w ∈ Icc (-1 : ℝ) 1 →
    t ∈ Icc (-1 : ℝ) 1 → 0 < Q₁ → 0 < Q₂ →
    |numer A B z w t Q₁ Q₂ i| ≤ C * (Q₁ ^ 2 + Q₂ ^ 2) ^ halfDeg i := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ
      Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_numer i).continuousOn
  refine ⟨|C|, abs_nonneg _, fun A B z w t Q₁ Q₂ hA hB hz hw ht h1 h2 => ?_⟩
  have hs : 0 < Q₁ ^ 2 + Q₂ ^ 2 := by positivity
  set r := √(Q₁ ^ 2 + Q₂ ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hs
  have hr2 : r ^ 2 = Q₁ ^ 2 + Q₂ ^ 2 := Real.sq_sqrt hs.le
  have l1 : Q₁ ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have l2 : Q₂ ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have e1 : r * (Q₁ / r) = Q₁ := by field_simp
  have e2 : r * (Q₂ / r) = Q₂ := by field_simp
  have h := hC (A, B, z, w, t, Q₁ / r, Q₂ / r) ⟨hA, hB, hz, hw, ht,
    ⟨by positivity, div_le_one_of_le₀ l1 hr0.le⟩, ⟨by positivity, div_le_one_of_le₀ l2 hr0.le⟩⟩
  have k := numer_smul A B z w t (Q₁ / r) (Q₂ / r) r i
  rw [e1, e2, hr2] at k
  rw [k, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Q₁ ^ 2 + Q₂ ^ 2) ^ halfDeg i), mul_comm]
  exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self C)) (by positivity)

/-! ### The weighted kernels -/

/-- `Q₃² ≥ (Q₁² + Q₂²) (1 - t²)/2`. -/
theorem le_third_mul (Q₁ Q₂ t : ℝ) :
    (Q₁ ^ 2 + Q₂ ^ 2) * (1 - t ^ 2) ≤ 2 * (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2) := by
  nlinarith [sq_nonneg (Q₁ + Q₂ * t), sq_nonneg (Q₂ + Q₁ * t)]

theorem weighted_numer_le {Q₁ Q₂ t N C : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (ht : t ^ 2 < 1)
    (hC : 0 ≤ C) (i : Fin 12) (hN : |N| ≤ C * (Q₁ ^ 2 + Q₂ ^ 2) ^ halfDeg i) :
    √(1 - t ^ 2) * |N / denom Q₁ Q₂ t i| ≤
      2 * C * ((√(1 - t ^ 2))⁻¹ * momentumWeight Q₁ Q₂ i) := by
  have hM : 0 < Q₁ ^ 2 + Q₂ ^ 2 := by positivity
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hs2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hS := third_pos h1 h2 ht
  have hl := le_third_mul Q₁ Q₂ t
  have hs1 : √(1 - t ^ 2) ^ 2 ≤ 1 := by rw [hs2]; nlinarith [sq_nonneg t]
  -- the two shapes of the quotient
  have k1 : ∀ d : ℕ, |N| ≤ C * (Q₁ ^ 2 + Q₂ ^ 2) ^ (d + 1) →
      √(1 - t ^ 2) * |N / (Q₁ ^ 2 + 2 * Q₁ * Q₂ * t + Q₂ ^ 2)| ≤
        2 * C * ((√(1 - t ^ 2))⁻¹ * (Q₁ ^ 2 + Q₂ ^ 2) ^ d) := by
    intro d hd
    rw [abs_div, abs_of_pos hS]
    calc _ ≤ √(1 - t ^ 2) * (C * (Q₁ ^ 2 + Q₂ ^ 2) ^ (d + 1) /
          ((Q₁ ^ 2 + Q₂ ^ 2) * √(1 - t ^ 2) ^ 2 / 2)) := by
          gcongr
          rw [hs2]
          linarith
      _ = _ := by
          field_simp
          ring
  have k2 : |N| ≤ C * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1 → √(1 - t ^ 2) * |N / 1| ≤
      2 * C * ((√(1 - t ^ 2))⁻¹ * (Q₁ ^ 2 + Q₂ ^ 2)) := by
    intro hd
    have h3 : √(1 - t ^ 2) ≤ (√(1 - t ^ 2))⁻¹ := by
      rw [← one_div, le_div_iff₀ hs]
      nlinarith
    rw [div_one]
    calc _ ≤ (√(1 - t ^ 2))⁻¹ * (C * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ C * ((√(1 - t ^ 2))⁻¹ * (Q₁ ^ 2 + Q₂ ^ 2)) := by positivity
          linarith
  have k0 : |N| ≤ C * (Q₁ ^ 2 + Q₂ ^ 2) ^ 1 → _ := k1 0
  have k3 : |N| ≤ C * (Q₁ ^ 2 + Q₂ ^ 2) ^ 2 → _ := k1 1
  rw [pow_zero] at k0
  rw [pow_one (Q₁ ^ 2 + Q₂ ^ 2)] at k3
  fin_cases i
  · exact k0 hN
  · exact k0 hN
  · exact k0 hN
  · exact k0 hN
  · exact k3 hN
  · exact k3 hN
  · exact k3 hN
  · exact k3 hN
  · exact k2 hN
  · exact k3 hN
  · exact k3 hN
  · exact k3 hN

theorem sq_lt_one_of_mem {t : ℝ} (h1 : -1 < t) (h2 : t < 1) : t ^ 2 < 1 := by nlinarith

theorem exists_kernel_bound {m : ℝ} (hm : 0 < m) (i : Fin 12) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Q₁ Q₂ t : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 →
      |weight Q₁ Q₂ t * kernel Q₁ Q₂ t m i| ≤
        C * ((√(1 - t ^ 2))⁻¹ * momentumWeight Q₁ Q₂ i) := by
  obtain ⟨C, hC, h⟩ := exists_numer_bound i
  refine ⟨m ^ 2 * (2 * C), by positivity, fun Q₁ Q₂ t h1 h2 h3 h4 => ?_⟩
  have ht := sq_lt_one_of_mem h3 h4
  have hz := angleZ_pos h1 h2 hm
  have hN := h (shrink Q₁ m) (shrink Q₂ m) (angleZ Q₁ Q₂ m) (angleRem Q₁ Q₂ t m) t Q₁ Q₂
    ⟨(shrink_pos _ _).le, (shrink_lt_one h1 hm).le⟩ ⟨(shrink_pos _ _).le, (shrink_lt_one h2 hm).le⟩
    ⟨hz.le, (angleZ_lt_one h1 h2 hm).le⟩ (abs_le.1 (abs_angleRem_le h1 h2 hm ht)) ⟨h3.le, h4.le⟩
    h1 h2
  have e : weight Q₁ Q₂ t * kernel Q₁ Q₂ t m i =
      √(1 - t ^ 2) * (Q₁ ^ 3 * Q₂ ^ 3 * kernel Q₁ Q₂ t m i) := by unfold weight; ring
  rw [e, kernel_eq_numer h1 h2 hm ht, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (by positivity : 0 < m ^ 2)]
  calc _ = m ^ 2 * (√(1 - t ^ 2) * |numer (shrink Q₁ m) (shrink Q₂ m) (angleZ Q₁ Q₂ m)
        (angleRem Q₁ Q₂ t m) t Q₁ Q₂ i / denom Q₁ Q₂ t i|) := by ring
    _ ≤ m ^ 2 * (2 * C * ((√(1 - t ^ 2))⁻¹ * momentumWeight Q₁ Q₂ i)) := by
        exact mul_le_mul_of_nonneg_left (weighted_numer_le h1 h2 ht hC i hN) (by positivity)
    _ = _ := by ring

theorem exists_leadKernel_bound (i : Fin 12) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Q₁ Q₂ t : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 →
      |weight Q₁ Q₂ t * leadKernel Q₁ Q₂ t i| ≤
        C * ((√(1 - t ^ 2))⁻¹ * momentumWeight Q₁ Q₂ i) := by
  obtain ⟨C, hC, h⟩ := exists_numer_bound i
  refine ⟨2 * C, by positivity, fun Q₁ Q₂ t h1 h2 h3 h4 => ?_⟩
  have ht := sq_lt_one_of_mem h3 h4
  have hN := h 1 1 0 0 t Q₁ Q₂ ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    ⟨by norm_num, zero_le_one⟩ ⟨h3.le, h4.le⟩ h1 h2
  have e : weight Q₁ Q₂ t * leadKernel Q₁ Q₂ t i =
      √(1 - t ^ 2) * (Q₁ ^ 3 * Q₂ ^ 3 * leadKernel Q₁ Q₂ t i) := by unfold weight; ring
  rw [e, leadKernel_eq_numer h1 h2 ht, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact weighted_numer_le h1 h2 ht hC i hN

/-! ### Measurability -/

theorem measurable_loopInt (i : Fin 12) : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
    loopInt (q.1.1 ^ 2) (q.1.2.1 ^ 2) (thirdSq q.1.1 q.1.2.1 q.1.2.2) q.2.1 q.2.2 i := by
  have hA : ∀ f g h : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ, Measurable f → Measurable g → Measurable h →
      Measurable fun q => denA (f q) (g q) (h q) q.2.1 q.2.2 := by
    intro f g h hf hg hh; unfold denA; fun_prop
  have hB : ∀ f g : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ, Measurable f → Measurable g →
      Measurable fun q => denB (f q) (g q) q.2.1 q.2.2 := by
    intro f g hf hg; unfold denB; fun_prop
  have m1 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => q.1.1 ^ 2 := by fun_prop
  have m2 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => q.1.2.1 ^ 2 := by fun_prop
  have m3 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => thirdSq q.1.1 q.1.2.1 q.1.2.2 := by
    unfold thirdSq; fun_prop
  have kinds : ∀ f g h : (ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ, Measurable f → Measurable g → Measurable h →
      Measurable (fun q => loopP (f q) (g q) (h q) q.2.1 q.2.2) ∧
      Measurable (fun q => loopQ (f q) (g q) (h q) q.2.1 q.2.2) ∧
      Measurable (fun q => loopR (f q) (g q) (h q) q.2.1 q.2.2) ∧
      Measurable (fun q => loopS (f q) (g q) (h q) q.2.1 q.2.2) ∧
      Measurable (fun q => loopT (f q) (g q) (h q) q.2.1 q.2.2) ∧
      Measurable (fun q => loopU (f q) (g q) (h q) q.2.1 q.2.2) := by
    intro f g h hf hg hh
    have a1 := hA f h g hf hh hg
    have a2 := hA h f g hh hf hg
    have b1 := hB h g hh hg
    have b2 := hB f g hf hg
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold loopP; fun_prop
    · unfold loopQ; fun_prop
    · unfold loopR; fun_prop
    · unfold loopS; fun_prop
    · unfold loopT; fun_prop
    · unfold loopU; fun_prop
  fin_cases i
  · exact (kinds _ _ _ m1 m2 m3).1
  · exact (kinds _ _ _ m1 m3 m2).1
  · exact (kinds _ _ _ m1 m2 m3).2.1
  · exact (kinds _ _ _ m1 m3 m2).2.1
  · exact (kinds _ _ _ m1 m2 m3).2.2.1
  · exact (kinds _ _ _ m3 m1 m2).2.2.1
  · exact (kinds _ _ _ m1 m3 m2).2.2.1
  · exact (kinds _ _ _ m3 m2 m1).2.2.2.1
  · exact (kinds _ _ _ m1 m2 m3).2.2.2.1
  · exact (kinds _ _ _ m1 m2 m3).2.2.2.2.1
  · exact (kinds _ _ _ m1 m3 m2).2.2.2.2.2.neg
  · exact (kinds _ _ _ m1 m2 m3).2.2.2.2.2

theorem measurable_arctan' : Measurable Real.arctan := Real.continuous_arctan.measurable

theorem measurable_kernel (m : ℝ) (i : Fin 12) :
    Measurable fun q : ℝ × ℝ × ℝ => kernel q.1 q.2.1 q.2.2 m i := by
  have ha : Measurable fun q : ℝ × ℝ × ℝ => root q.1 m := by unfold root; fun_prop
  have hb : Measurable fun q : ℝ × ℝ × ℝ => root q.2.1 m := by unfold root; fun_prop
  have hz : Measurable fun q : ℝ × ℝ × ℝ => angleZ q.1 q.2.1 m := by unfold angleZ; fun_prop
  have hX : Measurable fun q : ℝ × ℝ × ℝ => angleTerm q.1 q.2.1 q.2.2 m := by
    unfold angleTerm
    refine Measurable.div (measurable_arctan'.comp ?_) (by fun_prop)
    fun_prop
  fin_cases i
  · change Measurable fun q : ℝ × ℝ × ℝ => ker1 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker1; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker2 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker2; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker3 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker3; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker4 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker4; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker5 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker5; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker6 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker6; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker7 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker7; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker8 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker8; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker9 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker9; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker10 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker10; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker11 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker11; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => ker12 q.1 q.2.1 q.2.2 (m ^ 2) (root q.1 m) (root q.2.1 m)
      (angleTerm q.1 q.2.1 q.2.2 m)
    unfold ker12; fun_prop

theorem measurable_leadKernel (i : Fin 12) :
    Measurable fun q : ℝ × ℝ × ℝ => leadKernel q.1 q.2.1 q.2.2 i := by
  fin_cases i
  · change Measurable fun q : ℝ × ℝ × ℝ => lead1 q.1 q.2.1 q.2.2; unfold lead1; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead2 q.1 q.2.1 q.2.2; unfold lead2; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead3 q.1 q.2.1 q.2.2; unfold lead3; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead4 q.1 q.2.1 q.2.2; unfold lead4; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead5 q.1 q.2.1 q.2.2; unfold lead5; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead6 q.1 q.2.1 q.2.2; unfold lead6; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead7 q.1 q.2.1 q.2.2; unfold lead7; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead8 q.1 q.2.1 q.2.2; unfold lead8; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead9 q.1 q.2.1 q.2.2; unfold lead9; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead10 q.1 q.2.1 q.2.2; unfold lead10; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead11 q.1 q.2.1 q.2.2; unfold lead11; fun_prop
  · change Measurable fun q : ℝ × ℝ × ℝ => lead12 q.1 q.2.1 q.2.2; unfold lead12; fun_prop

theorem measurable_weight : Measurable fun q : ℝ × ℝ × ℝ => weight q.1 q.2.1 q.2.2 := by
  unfold weight; fun_prop

/-! ### Integrability in all five variables -/

theorem integrableOn_of_kernel_bound {k : ℝ × ℝ × ℝ → ℝ} (hk : Measurable k) {C : ℝ} (hC : 0 ≤ C)
    (i : Fin 12) (h : ∀ Q₁ Q₂ t : ℝ, 0 < Q₁ → 0 < Q₂ → -1 < t → t < 1 →
      |weight Q₁ Q₂ t * k (Q₁, Q₂, t)| ≤ C * ((√(1 - t ^ 2))⁻¹ * momentumWeight Q₁ Q₂ i)) :
    IntegrableOn (fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => weight q.1.1 q.1.2.1 q.1.2.2 * k q.1 *
      loopInt (q.1.1 ^ 2) (q.1.2.1 ^ 2) (thirdSq q.1.1 q.1.2.1 q.1.2.2) q.2.1 q.2.2 i)
      (domain ×ˢ feynTri) := by
  obtain ⟨G, hG, hGb⟩ := exists_loop_majorant i
  refine Integrable.mono' (hG.const_mul C) ?_ ?_
  · exact ((measurable_weight.comp measurable_fst).mul (hk.comp measurable_fst)).mul
      (measurable_loopInt i) |>.aestronglyMeasurable
  · refine ae_restrict_of_forall_mem (measurableSet_domain.prod measurableSet_feynTri) ?_
    rintro ⟨⟨Q₁, Q₂, t⟩, x, y⟩ hq
    have b := h Q₁ Q₂ t hq.1.1 hq.1.2.1 hq.1.2.2.1 hq.1.2.2.2
    have g := hGb _ hq
    simp only at g ⊢
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ C * ((√(1 - t ^ 2))⁻¹ * momentumWeight Q₁ Q₂ i) *
          |loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y i| := by gcongr
      _ = C * ((√(1 - t ^ 2))⁻¹ * (momentumWeight Q₁ Q₂ i *
          |loopInt (Q₁ ^ 2) (Q₂ ^ 2) (thirdSq Q₁ Q₂ t) x y i|)) := by ring
      _ ≤ _ := by gcongr

/-- Each of the twelve terms is absolutely integrable in the momenta and the Feynman variables. -/
theorem integrableOn_kernel_mul_loopInt {m : ℝ} (hm : 0 < m) (i : Fin 12) :
    IntegrableOn (fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
      weight q.1.1 q.1.2.1 q.1.2.2 * kernel q.1.1 q.1.2.1 q.1.2.2 m i *
        loopInt (q.1.1 ^ 2) (q.1.2.1 ^ 2) (thirdSq q.1.1 q.1.2.1 q.1.2.2) q.2.1 q.2.2 i)
      (domain ×ˢ feynTri) := by
  obtain ⟨C, hC, h⟩ := exists_kernel_bound hm i
  exact integrableOn_of_kernel_bound (measurable_kernel m i) hC i h

/-- The same with the leading kernels. -/
theorem integrableOn_leadKernel_mul_loopInt (i : Fin 12) :
    IntegrableOn (fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
      weight q.1.1 q.1.2.1 q.1.2.2 * leadKernel q.1.1 q.1.2.1 q.1.2.2 i *
        loopInt (q.1.1 ^ 2) (q.1.2.1 ^ 2) (thirdSq q.1.1 q.1.2.1 q.1.2.2) q.2.1 q.2.2 i)
      (domain ×ˢ feynTri) := by
  obtain ⟨C, hC, h⟩ := exists_leadKernel_bound i
  exact integrableOn_of_kernel_bound (measurable_leadKernel i) hC i h

/-! ### Fubini: the integrands over the momenta -/

/-- The integral over the triangle as an iterated interval integral. -/
theorem setIntegral_feynTri {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f feynTri) :
    ∫ p in feynTri, f p = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f (x, y) := by
  have hi : Integrable (feynTri.indicator f) (volume.prod volume) :=
    (integrable_indicator_iff measurableSet_feynTri).2 hf
  rw [← integral_indicator measurableSet_feynTri, Measure.volume_eq_prod, integral_prod _ hi,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem hx]
    rw [intervalIntegral.integral_of_le (by linarith [hx.2]), integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have : (x, y) ∈ feynTri ↔ y ∈ Ioo 0 (1 - x) := by
      constructor
      · rintro ⟨_, h2, h3⟩
        exact ⟨h2, by simp only at h3; linarith⟩
      · rintro ⟨h2, h3⟩
        exact ⟨hx.1, h2, by simp only; linarith⟩
    simp only [indicator, this]
  · simp only [indicator_of_notMem hx]
    have : ∀ y, (x, y) ∉ feynTri := by
      rintro y ⟨h1, h2, h3⟩
      exact hx ⟨h1, by simp only at h2 h3; linarith⟩
    simp [indicator, this]

/-- From five variables to the three momentum variables. -/
theorem integrableOn_mul_loopFun {k : ℝ × ℝ × ℝ → ℝ} {i : Fin 12}
    (h : IntegrableOn (fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => k q.1 *
      loopInt (q.1.1 ^ 2) (q.1.2.1 ^ 2) (thirdSq q.1.1 q.1.2.1 q.1.2.2) q.2.1 q.2.2 i)
      (domain ×ˢ feynTri)) :
    IntegrableOn (fun q => k q * loopFun q.1 q.2.1 q.2.2 i) domain := by
  have h' : Integrable (fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ => k q.1 *
      loopInt (q.1.1 ^ 2) (q.1.2.1 ^ 2) (thirdSq q.1.1 q.1.2.1 q.1.2.2) q.2.1 q.2.2 i)
      ((volume.restrict domain).prod (volume.restrict feynTri)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  refine h'.integral_prod_left.congr ?_
  filter_upwards [h'.prod_right_ae] with q hq
  have e := setIntegral_feynTri hq
  simp only at e ⊢
  rw [e]
  simp only [intervalIntegral.integral_const_mul]
  rfl

/-- Absolute convergence of the light-by-light integral, term by term. -/
theorem integrableOn_kernel_mul_loopFun {m : ℝ} (hm : 0 < m) (i : Fin 12) :
    IntegrableOn (fun q : ℝ × ℝ × ℝ => weight q.1 q.2.1 q.2.2 * kernel q.1 q.2.1 q.2.2 m i *
      loopFun q.1 q.2.1 q.2.2 i) domain :=
  integrableOn_mul_loopFun (integrableOn_kernel_mul_loopInt hm i)

theorem integrableOn_leadKernel_mul_loopFun (i : Fin 12) :
    IntegrableOn (fun q : ℝ × ℝ × ℝ => weight q.1 q.2.1 q.2.2 * leadKernel q.1 q.2.1 q.2.2 i *
      loopFun q.1 q.2.1 q.2.2 i) domain :=
  integrableOn_mul_loopFun (integrableOn_leadKernel_mul_loopInt i)

/-- The integrand of `lblMaster m` is integrable. -/
theorem integrableOn_lblMaster {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun q : ℝ × ℝ × ℝ => weight q.1 q.2.1 q.2.2 *
      ∑ i, kernel q.1 q.2.1 q.2.2 m i * loopFun q.1 q.2.1 q.2.2 i) domain := by
  have h := integrable_finsetSum Finset.univ fun i _ => integrableOn_kernel_mul_loopFun hm i
  refine h.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Finset.mul_sum, mul_assoc]

/-- The integrand of `lblLead` is integrable. -/
theorem integrableOn_lblLead :
    IntegrableOn (fun q : ℝ × ℝ × ℝ => weight q.1 q.2.1 q.2.2 *
      ∑ i, leadKernel q.1 q.2.1 q.2.2 i * loopFun q.1 q.2.1 q.2.2 i) domain := by
  have h := integrable_finsetSum Finset.univ fun i _ => integrableOn_leadKernel_mul_loopFun i
  refine h.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Finset.mul_sum, mul_assoc]

end QED.TotalProof.Lbl

end
