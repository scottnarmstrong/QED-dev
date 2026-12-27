/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.MeanPattern
public import QED.FourLoop.LoopC.SmallWeight

/-!
# Group IV(c): the factor of one outer momentum

* `weight_pathElec`: the bound of an electron line has the properties that the certificates use;
* `slotVal R`: the factor of a momentum with the powers `R`;
* `slotVal_small`, `slotVal_gain`, `slotVal_large`: **its bounds for small and large momenta** by
  the factors `Size.fac`, with a small power of `1 + ‖v‖` to spare.
-/

@[expose] public section

open MeasureTheory

namespace QED.FourLoop.LoopC

open QED.FourLoop.LoopB.Link (pathElec pathElec_nonneg measurable_pathElec pathElec_large loopFac
  slack)

/-- The bound of an electron line on the path. -/
theorem weight_pathElec : Weight pathElec where
  measurable := measurable_pathElec
  nonneg := pathElec_nonneg
  small s a _ _ θ h1 h2 hθ := by
    refine (integrableOn_small_nat hθ h1 h2).congr_fun (fun v _ => ?_)
      (measurableSet_lt measurable_norm measurable_const)
    simp only [Real.rpow_neg (norm_nonneg v), Real.rpow_natCast]

/-- The factor of a momentum: the factors of the numerator, and the bounds of the inverse lines. -/
noncomputable def slotVal (R : Raw) (v : Fin 4 → ℝ) : ℝ :=
  (1 + ‖v‖) ^ R.n * ‖v‖ ^ R.m * (‖v‖ ^ 2)⁻¹ ^ R.P * pathElec v ^ R.E * ((1 + ‖v‖) ^ 2)⁻¹ ^ R.W

variable {R : Raw} {v : Fin 4 → ℝ}

theorem slotVal_nonneg (R : Raw) (v : Fin 4 → ℝ) : 0 ≤ slotVal R v := by
  have := pathElec_nonneg v
  unfold slotVal
  positivity

theorem slotVal_zero (h : R.Zero) (v : Fin 4 → ℝ) : slotVal R v = 1 := by
  rw [Raw.Zero] at h
  subst h
  simp [slotVal]

/-- A small momentum. -/
theorem slotVal_small (h : R.Pos) (hv : v ≠ 0) (hv1 : ‖v‖ < 1) :
    slotVal R v * (1 + ‖v‖) ^ slack ≤ 2 ^ (R.n + 1) * (Size.small R.s R.a).fac pathElec v := by
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have he := pathElec_nonneg v
  have e1 : ‖v‖ ^ R.m * (‖v‖ ^ 2)⁻¹ ^ R.P = (‖v‖ ^ R.s)⁻¹ := by
    have h2 : 2 * R.P = R.m + R.s := by have := h.1; rw [Raw.s]; omega
    rw [inv_pow, ← pow_mul, h2, pow_add]
    field_simp
  have h1 : (1 + ‖v‖) ^ R.n ≤ 2 ^ R.n := by gcongr; linarith
  have h2 : ((1 + ‖v‖) ^ 2)⁻¹ ^ R.W ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have h3 : (1 + ‖v‖) ^ slack ≤ 2 := by
    refine (Real.rpow_le_rpow (by positivity) (by linarith : 1 + ‖v‖ ≤ 2)
      (by norm_num [slack])).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [slack] :
      slack ≤ 1)).trans_eq (Real.rpow_one 2)
  simp only [Size.fac, hv1, ite_true, Real.rpow_neg (norm_nonneg v), Real.rpow_natCast]
  calc _ = (1 + ‖v‖) ^ R.n * (‖v‖ ^ R.m * (‖v‖ ^ 2)⁻¹ ^ R.P) * pathElec v ^ R.E *
        ((1 + ‖v‖) ^ 2)⁻¹ ^ R.W * (1 + ‖v‖) ^ slack := by rw [slotVal]; ring
    _ ≤ 2 ^ R.n * (‖v‖ ^ R.s)⁻¹ * pathElec v ^ R.E * 1 * 2 := by rw [e1]; gcongr
    _ = _ := by rw [Raw.a]; ring

/-- A small momentum with one power of the length more. -/
theorem slotVal_gain (h : R.Pos) (hs : 1 ≤ R.s) (hv : v ≠ 0) (hv1 : ‖v‖ < 1) :
    ‖v‖ * (slotVal R v * (1 + ‖v‖) ^ slack) ≤
      2 ^ (R.n + 1) * (Size.small (R.s - 1) R.a).fac pathElec v := by
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  refine (mul_le_mul_of_nonneg_left (slotVal_small h hv hv1) h0.le).trans_eq ?_
  obtain ⟨k, hk⟩ : ∃ k, R.s = k + 1 := ⟨R.s - 1, by omega⟩
  simp only [Size.fac, hv1, ite_true, Real.rpow_neg (norm_nonneg v), Real.rpow_natCast, hk,
    Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp
  ring

/-- A large momentum. -/
theorem slotVal_large (h : R.Pos) (hv1 : 1 ≤ ‖v‖) :
    slotVal R v * (1 + ‖v‖) ^ slack ≤ 4 ^ R.P * 6 ^ R.E * (Size.large R.u).fac pathElec v := by
  have he := pathElec_nonneg v
  set b := 1 + ‖v‖ with hb
  have hb0 : 0 < b := by positivity
  have h1 : (‖v‖ ^ 2)⁻¹ ≤ 4 * (b ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : pathElec v ≤ 6 * (b ^ 2)⁻¹ := by
    have h3 := pathElec_large v hv1
    have h4 : ‖v‖ ^ (-2 : ℤ) = (‖v‖ ^ 2)⁻¹ := by rw [zpow_neg]; rfl
    rw [h4] at h3
    have : 0 ≤ (b ^ 2)⁻¹ := by positivity
    linarith
  have h3 : ‖v‖ ≤ b := by linarith
  have hu : R.u ≠ 0 := by have := h.2; rw [Raw.u]; omega
  have e1 : (b ^ 2)⁻¹ ^ R.P * (b ^ 2)⁻¹ ^ R.E * (b ^ 2)⁻¹ ^ R.W * (b ^ R.n * b ^ R.m) =
      (b ^ R.u)⁻¹ := by
    have h4 : 2 * (R.P + R.E + R.W) = R.n + R.m + R.u := by have := h.2; rw [Raw.u]; omega
    rw [← pow_add, ← pow_add, inv_pow, ← pow_mul, h4, pow_add, pow_add]
    field_simp
  have e2 : (Size.large R.u).fac pathElec v = (b ^ R.u)⁻¹ * b ^ slack := by
    simp only [Size.fac, loopFac, hu, ite_false]
    rw [← hb, sub_eq_add_neg, Real.rpow_add hb0, Real.rpow_neg hb0.le, Real.rpow_natCast, mul_comm]
  rw [e2, ← e1]
  calc _ ≤ b ^ R.n * b ^ R.m * (4 * (b ^ 2)⁻¹) ^ R.P * (6 * (b ^ 2)⁻¹) ^ R.E *
        (b ^ 2)⁻¹ ^ R.W * b ^ slack := by unfold slotVal; rw [← hb]; gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

theorem fac_nonneg (z : Size) (v : Fin 4 → ℝ) : 0 ≤ z.fac pathElec v :=
  z.fac_nonneg weight_pathElec v

/-- The sum of the factors for small and for large momenta. -/
noncomputable def sumFac (L : List Size) (v : Fin 4 → ℝ) : ℝ :=
  (L.map fun z => z.fac pathElec v).sum

theorem sumFac_nonneg (L : List Size) (v : Fin 4 → ℝ) : 0 ≤ sumFac L v :=
  List.sum_nonneg fun x hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact fac_nonneg z v

/-- **The bound for all momenta**, with a constant that depends only on the powers. -/
theorem exists_slotVal_le (R : Raw) : ∃ C, 1 ≤ C ∧
    (R.Pos → ∀ v : Fin 4 → ℝ, v ≠ 0 →
      slotVal R v * (1 + ‖v‖) ^ slack ≤ C * sumFac R.sizes v ∧
      (‖v‖ < 1 → slotVal R v * (1 + ‖v‖) ^ slack ≤ C * sumFac [.small R.s R.a] v) ∧
      (‖v‖ < 1 → 1 ≤ R.s →
        ‖v‖ * (slotVal R v * (1 + ‖v‖) ^ slack) ≤ C * sumFac [.small (R.s - 1) R.a] v) ∧
      (1 ≤ ‖v‖ → slotVal R v * (1 + ‖v‖) ^ slack ≤ C * sumFac [.large R.u] v)) ∧
    (R.Pos ∨ R.Zero → ∀ v : Fin 4 → ℝ, v ≠ 0 → slotVal R v ≤ C * sumFac R.sizes v) := by
  set C : ℝ := 2 ^ (R.n + 1) + 4 ^ R.P * 6 ^ R.E with hC
  have c1 : (2 : ℝ) ^ (R.n + 1) ≤ C := le_add_of_nonneg_right (by positivity)
  have c2 : (4 : ℝ) ^ R.P * 6 ^ R.E ≤ C := le_add_of_nonneg_left (by positivity)
  have c3 : 1 ≤ C := (one_le_pow₀ (by norm_num)).trans c1
  have single (z : Size) (v) : sumFac [z] v = z.fac pathElec v := by simp [sumFac]
  have key (h : R.Pos) (v : Fin 4 → ℝ) (hv : v ≠ 0) :
      slotVal R v * (1 + ‖v‖) ^ slack ≤ C * sumFac R.sizes v ∧
      (‖v‖ < 1 → slotVal R v * (1 + ‖v‖) ^ slack ≤ C * sumFac [.small R.s R.a] v) ∧
      (‖v‖ < 1 → 1 ≤ R.s →
        ‖v‖ * (slotVal R v * (1 + ‖v‖) ^ slack) ≤ C * sumFac [.small (R.s - 1) R.a] v) ∧
      (1 ≤ ‖v‖ → slotVal R v * (1 + ‖v‖) ^ slack ≤ C * sumFac [.large R.u] v) := by
    have k1 (h1 : ‖v‖ < 1) := (slotVal_small h hv h1).trans
      (mul_le_mul_of_nonneg_right c1 (fac_nonneg _ v))
    have k2 (h1 : 1 ≤ ‖v‖) := (slotVal_large h h1).trans
      (mul_le_mul_of_nonneg_right c2 (fac_nonneg _ v))
    refine ⟨?_, fun h1 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
    · have hz : ¬ R.Zero := fun h0 => by
        rw [Raw.Zero] at h0
        have := h.2
        simp [h0] at this
      have f1 := fac_nonneg (.small R.s R.a) v
      have f2 := fac_nonneg (.large R.u) v
      have e : sumFac R.sizes v = (Size.small R.s R.a).fac pathElec v +
          (Size.large R.u).fac pathElec v := by
        rw [Raw.sizes, ite_eq_right hz]
        simp [sumFac]
      rw [e]
      rcases lt_or_ge ‖v‖ 1 with h1 | h1
      · exact (k1 h1).trans (by gcongr; linarith)
      · exact (k2 h1).trans (by gcongr; linarith)
    · rw [single]; exact k1 h1
    · rw [single]
      exact (slotVal_gain h h2 hv h1).trans (mul_le_mul_of_nonneg_right c1 (fac_nonneg _ v))
    · rw [single]; exact k2 h1
  refine ⟨C, c3, key, fun h v hv => ?_⟩
  rcases h with h | h
  · refine le_trans (le_mul_of_one_le_right (slotVal_nonneg R v) ?_) (key h v hv).1
    exact Real.one_le_rpow (by linarith [norm_nonneg v]) (by norm_num [slack])
  · rw [slotVal_zero h, Raw.sizes, ite_eq_left h, single]
    simpa [Size.fac, loopFac] using c3

end QED.FourLoop.LoopC

end
