/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P1FXi
public import QED.Polylog.DilogPM
public import QED.Polylog.Deriv
import QED.Polylog.ParamHPL

/-!
# Set (d), master `I₂`: the `ξ`-integral of the `ℓ²`-moment

With `k = ξ (1 - ξ)`, `0 < t ≤ 1` and `λ = (1 - t)² / t` (that is `λ = p² / (1 - p)`,
`p = 1 - t`),

  `X(t) = ∫₀¹ log² (1 + λ k) / k dξ
    = 12 ζ(3) - 2/3 log³ t - 8 log t Li₂(-t) + 16 Li₃(-t) + 2 π² / 3 log t`
  (`QED.ThreeLoopD.i2P2X`).

We differentiate in `λ`: `d/dλ ∫ log² (1 + λ k) / k = 2 ∫ log (1 + λ k) / (1 + λ k)`. Since
`1 + λ k = u v / (1 - p)` with `u = 1 - p + p ξ`, `v = 1 - p ξ`, `u + v = 2 - p`, the last
integrand is `2 (1 - p) / (p (2 - p))` times
`(L₁ + L₂ - c)(L₂' - L₁')`, `L₁ = log v`, `L₂ = log u`, `c = log (1 - p)`, which has the
primitive `(L₂ - c)² / 2 - L₁² / 2 + c L₁ + d (L₂ - L₁) - Li₂(u / (2 - p)) + Li₂(v / (2 - p))`,
`d = log (2 - p)` (`QED.ThreeLoopD.i2P2XiPrim`). The two Landen identities
`QED.Polylog.Li_two_div_one_add`, `QED.Polylog.Li_two_inv_one_add` turn the boundary values into
the derivative of `X` after multiplying by `dλ/dt`, and `X(1) = 0`.

## Main definitions

* `QED.ThreeLoopD.i2P2X`.

## Main results

* `QED.ThreeLoopD.i2P2Xi_value`, `QED.ThreeLoopD.i2P2Xi_lint`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology QED.Polylog
open scoped Interval

namespace QED.ThreeLoopD

/-- `X(t) = 12 ζ(3) - 2/3 log³ t - 8 log t Li₂(-t) + 16 Li₃(-t) + 2 π² / 3 log t`. -/
noncomputable def i2P2X (t : ℝ) : ℝ :=
  12 * zeta3 - 2 / 3 * log t ^ 3 - 8 * log t * Li₂ (-t) + 16 * Li₃ (-t) +
    2 * π ^ 2 / 3 * log t

/-- The `ξ`-integrand `log² (1 + μ k) / k`. -/
noncomputable def i2P2XiF (μ ξ : ℝ) : ℝ := log (1 + μ * (ξ * (1 - ξ))) ^ 2 / (ξ * (1 - ξ))

/-- Its `μ`-derivative, `2 log (1 + μ k) k / (1 + μ k) / k`. -/
noncomputable def i2P2XiF' (μ ξ : ℝ) : ℝ :=
  2 * log (1 + μ * (ξ * (1 - ξ))) * (ξ * (1 - ξ)) / (1 + μ * (ξ * (1 - ξ))) / (ξ * (1 - ξ))

/-- `μ ↦ ∫₀¹ log² (1 + μ k) / k`. -/
noncomputable def i2P2XiG (μ : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..1, i2P2XiF μ ξ

theorem i2P2Xi_abs_log_le {y : ℝ} (hy : 1 / 2 ≤ y) : |log y| ≤ 2 * |y - 1| := by
  have hy0 : 0 < y := by linarith
  rcases le_total 1 y with h | h
  · rw [abs_of_nonneg (log_nonneg h), abs_of_nonneg (by linarith)]
    linarith [log_le_sub_one_of_pos hy0]
  · rw [abs_of_nonpos (log_nonpos hy0.le h), abs_of_nonpos (by linarith)]
    have := one_sub_inv_le_log_of_pos hy0
    have : 1 - y⁻¹ ≥ 2 * (y - 1) := by
      rw [ge_iff_le, ← sub_nonneg]
      have : 1 - y⁻¹ - 2 * (y - 1) = (1 - y) * (2 * y - 1) / y := by field_simp; ring
      rw [this]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hy0.le
    linarith

/-- `log² (1 + μ k) / k` is integrable on `[0, 1]` for `μ ≥ 0` (it is bounded by `μ²`). -/
theorem i2P2Xi_intervalIntegrable {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) :
    IntervalIntegrable (i2P2XiF μ₀) volume 0 1 := by
  have hmeasF : AEStronglyMeasurable (i2P2XiF μ₀) (volume.restrict (Ι (0 : ℝ) 1)) :=
    (by unfold i2P2XiF; fun_prop : Measurable (i2P2XiF μ₀)).aestronglyMeasurable
  refine (intervalIntegrable_const (c := μ₀ ^ 2)).mono_fun hmeasF ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun ξ hξ => ?_
  simp only [i2P2XiF, norm_div, Real.norm_eq_abs]
  rcases i2P1FXi_k_mem hξ with h | h
  · have hk4 := i2P1FXi_k_le ξ
    have hl0 : 0 ≤ log (1 + μ₀ * (ξ * (1 - ξ))) := log_nonneg (by nlinarith)
    have hl1 : log (1 + μ₀ * (ξ * (1 - ξ))) ≤ μ₀ * (ξ * (1 - ξ)) := by
      have := log_le_sub_one_of_pos (show 0 < 1 + μ₀ * (ξ * (1 - ξ)) by nlinarith)
      linarith
    rw [abs_of_pos h, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), div_le_iff₀ h]
    calc log (1 + μ₀ * (ξ * (1 - ξ))) ^ 2 ≤ (μ₀ * (ξ * (1 - ξ))) ^ 2 :=
          pow_le_pow_left₀ hl0 hl1 2
      _ ≤ μ₀ ^ 2 * (ξ * (1 - ξ)) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  · rw [h]; simp; positivity

theorem i2P2XiF'_eq {μ ξ : ℝ} (hk : ξ * (1 - ξ) ≠ 0) :
    i2P2XiF' μ ξ = 2 * log (1 + μ * (ξ * (1 - ξ))) / (1 + μ * (ξ * (1 - ξ))) := by
  simp only [i2P2XiF']
  rw [div_right_comm, mul_div_cancel_right₀ _ hk]

/-- **The `μ`-derivative** of `∫₀¹ log² (1 + μ k) / k` at `μ₀ ≥ 0`. -/
theorem i2P2Xi_hasDerivAt {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) :
    HasDerivAt i2P2XiG (∫ ξ in (0 : ℝ)..1, i2P2XiF' μ₀ ξ) μ₀ := by
  have hk : ∀ ξ ∈ Ι (0 : ℝ) 1, 0 ≤ ξ * (1 - ξ) := fun ξ hξ =>
    (i2P1FXi_k_mem hξ).elim le_of_lt ge_of_eq
  have hmeasF : ∀ μ, AEStronglyMeasurable (i2P2XiF μ) (volume.restrict (Ι (0 : ℝ) 1)) :=
    fun μ => (by unfold i2P2XiF; fun_prop : Measurable (i2P2XiF μ)).aestronglyMeasurable
  have hnb : Ioo (-2 : ℝ) (μ₀ + 1) ∈ 𝓝 μ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := i2P2XiF) (F' := i2P2XiF') (bound := fun _ => 2 * (μ₀ + 2)) hnb
    (Eventually.of_forall hmeasF) ?_
    (by unfold i2P2XiF'; fun_prop : Measurable (i2P2XiF' μ₀)).aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · exact i2P2Xi_intervalIntegrable hμ₀
  · refine Eventually.of_forall fun ξ hξ μ hμ => ?_
    have h1 := i2P1FXi_one_add_pos hμ.1 (hk ξ hξ)
    have hk4 := i2P1FXi_k_le ξ
    rw [Real.norm_eq_abs]
    rcases i2P1FXi_k_mem hξ with h | h
    · have h2 : 0 < 1 + μ * (ξ * (1 - ξ)) := by linarith
      have hl := i2P2Xi_abs_log_le h1
      rw [show 1 + μ * (ξ * (1 - ξ)) - 1 = μ * (ξ * (1 - ξ)) by ring, abs_mul,
        abs_of_pos h] at hl
      have hμa : |μ| ≤ μ₀ + 2 := abs_le.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
      rw [i2P2XiF'_eq h.ne', abs_div, abs_mul, abs_of_pos h2, abs_two, div_le_iff₀ h2]
      have : 2 * |log (1 + μ * (ξ * (1 - ξ)))| ≤ 4 * (μ₀ + 2) * (ξ * (1 - ξ)) := by
        nlinarith [abs_nonneg μ]
      nlinarith
    · simp only [i2P2XiF']; rw [h]; simp; positivity
  · refine Eventually.of_forall fun ξ hξ μ hμ => ?_
    have h1 := i2P1FXi_one_add_pos hμ.1 (hk ξ hξ)
    have := ((((hasDerivAt_id μ).mul_const (ξ * (1 - ξ))).const_add 1).log (by
      simp only [id]; linarith)).pow 2 |>.div_const (ξ * (1 - ξ))
    refine this.congr_deriv ?_
    simp only [i2P2XiF', id, Nat.cast_ofNat]
    ring

/-- The primitive of `2 log (1 + λ k) / (1 + λ k)` in `ξ`, at `λ = p² / (1 - p)`. -/
noncomputable def i2P2XiPrim (p ξ : ℝ) : ℝ :=
  2 * (1 - p) / (p * (2 - p)) *
    ((log (1 - p + p * ξ) - log (1 - p)) ^ 2 / 2 - log (1 - p * ξ) ^ 2 / 2 +
      log (1 - p) * log (1 - p * ξ) +
      log (2 - p) * (log (1 - p + p * ξ) - log (1 - p * ξ)) -
      Li₂ ((1 - p + p * ξ) / (2 - p)) + Li₂ ((1 - p * ξ) / (2 - p)))

/-- **The `μ`-derivative at `μ = λ(p)`**: `2 ∫₀¹ log (1 + λ k) / (1 + λ k) dξ
= 2 (1 - p) / (p (2 - p)) (c² - 2 c d - 2 Li₂(1 / (2 - p)) + 2 Li₂((1 - p) / (2 - p)))`. -/
theorem i2P2Xi_deriv_value {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∫ ξ in (0 : ℝ)..1, i2P2XiF' (p ^ 2 / (1 - p)) ξ =
      2 * (1 - p) / (p * (2 - p)) * (log (1 - p) ^ 2 - 2 * log (1 - p) * log (2 - p) -
        2 * Li₂ (1 / (2 - p)) + 2 * Li₂ ((1 - p) / (2 - p))) := by
  obtain ⟨hp0, hp1⟩ := hp
  have h1p : 0 < 1 - p := by linarith
  have h2p : 0 < 2 - p := by linarith
  have hpos1 : ∀ ξ ∈ Icc (0 : ℝ) 1, 0 < 1 - p + p * ξ := fun ξ hξ => by nlinarith [hξ.1]
  have hpos2 : ∀ ξ ∈ Icc (0 : ℝ) 1, 0 < 1 - p * ξ := fun ξ hξ => by nlinarith [hξ.2]
  have hlt1 : ∀ ξ ∈ Icc (0 : ℝ) 1, (1 - p + p * ξ) / (2 - p) < 1 := fun ξ hξ => by
    rw [div_lt_one h2p]; nlinarith [hξ.2]
  have hlt2 : ∀ ξ ∈ Icc (0 : ℝ) 1, (1 - p * ξ) / (2 - p) < 1 := fun ξ hξ => by
    rw [div_lt_one h2p]; nlinarith [hξ.1]
  have hmeas : Measurable (i2P2XiF' (p ^ 2 / (1 - p))) := by unfold i2P2XiF'; fun_prop
  have hμ0 : 0 ≤ p ^ 2 / (1 - p) := by positivity
  have hint : IntervalIntegrable (i2P2XiF' (p ^ 2 / (1 - p))) volume 0 1 := by
    refine (intervalIntegrable_const (c := 2 * (p ^ 2 / (1 - p) + 2))).mono_fun
      hmeas.aestronglyMeasurable ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun ξ hξ => ?_
    have hk0 : 0 ≤ ξ * (1 - ξ) := (i2P1FXi_k_mem hξ).elim le_of_lt ge_of_eq
    have hk4 := i2P1FXi_k_le ξ
    have h1 := i2P1FXi_one_add_pos (show (-2 : ℝ) < p ^ 2 / (1 - p) by linarith) hk0
    rw [Real.norm_eq_abs]
    rcases i2P1FXi_k_mem hξ with h | h
    · have h2 : 0 < 1 + p ^ 2 / (1 - p) * (ξ * (1 - ξ)) := by linarith
      have hl := i2P2Xi_abs_log_le h1
      rw [show 1 + p ^ 2 / (1 - p) * (ξ * (1 - ξ)) - 1 = p ^ 2 / (1 - p) * (ξ * (1 - ξ)) by
        ring, abs_mul, abs_of_pos h, abs_of_nonneg hμ0] at hl
      rw [i2P2XiF'_eq h.ne', abs_div, abs_mul, abs_of_pos h2, abs_two, div_le_iff₀ h2,
        Real.norm_eq_abs,
        abs_of_pos (show (0 : ℝ) < 2 * (p ^ 2 / (1 - p) + 2) by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hk4 hμ0]
    · simp only [i2P2XiF']; rw [h]; simp
  have hcont : ContinuousOn (i2P2XiPrim p) (Icc 0 1) := by
    have c1 : ContinuousOn (fun ξ => log (1 - p + p * ξ)) (Icc 0 1) :=
      ContinuousOn.log (by fun_prop) fun ξ hξ => (hpos1 ξ hξ).ne'
    have c2 : ContinuousOn (fun ξ => log (1 - p * ξ)) (Icc 0 1) :=
      ContinuousOn.log (by fun_prop) fun ξ hξ => (hpos2 ξ hξ).ne'
    have c3 : ContinuousOn (fun ξ => Li₂ ((1 - p + p * ξ) / (2 - p))) (Icc 0 1) :=
      continuousOn_Li₂.comp (by fun_prop) fun ξ hξ =>
        ⟨by have := hpos1 ξ hξ; have : 0 < (1 - p + p * ξ) / (2 - p) := by positivity
            linarith, (hlt1 ξ hξ).le⟩
    have c4 : ContinuousOn (fun ξ => Li₂ ((1 - p * ξ) / (2 - p))) (Icc 0 1) :=
      continuousOn_Li₂.comp (by fun_prop) fun ξ hξ =>
        ⟨by have := hpos2 ξ hξ; have : 0 < (1 - p * ξ) / (2 - p) := by positivity
            linarith, (hlt2 ξ hξ).le⟩
    unfold i2P2XiPrim
    exact continuousOn_const.mul (((((c1.sub continuousOn_const).pow 2).div_const 2).sub
      ((c2.pow 2).div_const 2)).add (continuousOn_const.mul c2) |>.add
      (continuousOn_const.mul (c1.sub c2)) |>.sub c3 |>.add c4)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont (fun ξ hξ => ?_) hint]
  · simp only [i2P2XiPrim, mul_zero, sub_zero, mul_one, log_one, add_zero,
      show 1 - p + p = (1 : ℝ) by ring]
    ring
  · have hξ' : ξ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hξ
    have hk : 0 < ξ * (1 - ξ) := mul_pos hξ.1 (by linarith [hξ.2])
    have e1 := hpos1 ξ hξ'
    have e2 := hpos2 ξ hξ'
    have z1 : 0 < (1 - p + p * ξ) / (2 - p) := by positivity
    have z2 : 0 < (1 - p * ξ) / (2 - p) := by positivity
    have l1 : |(1 - p + p * ξ) / (2 - p)| < 1 := by
      rw [abs_of_pos z1]; exact hlt1 ξ hξ'
    have l2 : |(1 - p * ξ) / (2 - p)| < 1 := by
      rw [abs_of_pos z2]; exact hlt2 ξ hξ'
    have dA : HasDerivAt (fun ξ => log (1 - p + p * ξ)) (p / (1 - p + p * ξ)) ξ := by
      have := (((hasDerivAt_id ξ).const_mul p).const_add (1 - p)).log e1.ne'
      simpa using this
    have dB : HasDerivAt (fun ξ => log (1 - p * ξ)) (-p / (1 - p * ξ)) ξ := by
      have := (((hasDerivAt_id ξ).const_mul p).const_sub 1).log e2.ne'
      simpa [neg_div] using this
    have dC : HasDerivAt (fun ξ => Li₂ ((1 - p + p * ξ) / (2 - p)))
        (-log (1 - (1 - p + p * ξ) / (2 - p)) / ((1 - p + p * ξ) / (2 - p)) * (p / (2 - p)))
        ξ := by
      have := (hasDerivAt_Li₂ l1 z1.ne').comp ξ
        ((((hasDerivAt_id ξ).const_mul p).const_add (1 - p)).div_const (2 - p))
      exact this.congr_deriv (by ring)
    have dD : HasDerivAt (fun ξ => Li₂ ((1 - p * ξ) / (2 - p)))
        (-log (1 - (1 - p * ξ) / (2 - p)) / ((1 - p * ξ) / (2 - p)) * (-p / (2 - p))) ξ := by
      have := (hasDerivAt_Li₂ l2 z2.ne').comp ξ
        ((((hasDerivAt_id ξ).const_mul p).const_sub 1).div_const (2 - p))
      exact this.congr_deriv (by ring)
    have hd := ((((((dA.sub_const (log (1 - p))).pow 2).div_const 2).sub
      ((dB.pow 2).div_const 2)).add (dB.const_mul (log (1 - p)))).add
      ((dA.sub dB).const_mul (log (2 - p)))).sub dC |>.add dD |>.const_mul
        (2 * (1 - p) / (p * (2 - p)))
    unfold i2P2XiPrim
    refine hd.congr_deriv ?_
    have q1 : 1 - (1 - p + p * ξ) / (2 - p) = (1 - p * ξ) / (2 - p) := by field_simp; ring
    have q2 : 1 - (1 - p * ξ) / (2 - p) = (1 - p + p * ξ) / (2 - p) := by field_simp; ring
    rw [q1, q2, log_div e2.ne' h2p.ne', log_div e1.ne' h2p.ne']
    rw [i2P2XiF'_eq hk.ne',
      show 1 + p ^ 2 / (1 - p) * (ξ * (1 - ξ)) = (1 - p * ξ) * (1 - p + p * ξ) / (1 - p) by
        field_simp; ring,
      log_div (by positivity) h1p.ne', log_mul e2.ne' e1.ne']
    field_simp
    ring

private theorem i2P2XiX_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i2P2X
      (-2 / t * (log t ^ 2 - 4 * log t * log (1 + t) - 4 * Li₂ (-t) - π ^ 2 / 3)) t := by
  have ht0 := ht.1
  have ha : |-t| < 1 := by rw [abs_neg, abs_of_pos ht0]; exact ht.2
  have hneg := (hasDerivAt_id t).neg
  have dl := hasDerivAt_log ht0.ne'
  have d2 := (hasDerivAt_Li₂ ha (neg_ne_zero.mpr ht0.ne')).comp t hneg
  have d3 := (hasDerivAt_Li₃ ha (neg_ne_zero.mpr ht0.ne')).comp t hneg
  unfold i2P2X
  have hd := (((((dl.pow 3).const_mul (2 / 3)).const_sub (12 * zeta3)).sub
    ((dl.mul d2).const_mul 8)).add (d3.const_mul 16) |>.add
    (dl.const_mul (2 * π ^ 2 / 3)))
  convert hd using 1
  · funext s
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply,
      mul_assoc]
  simp only [Function.comp_apply, sub_neg_eq_add, Nat.cast_ofNat]
  field_simp [ht0.ne']
  ring

private theorem i2P2XiG_comp_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => i2P2XiG ((1 - s) ^ 2 / s))
      (-2 / t * (log t ^ 2 - 4 * log t * log (1 + t) - 4 * Li₂ (-t) - π ^ 2 / 3)) t := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hp : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have dLambda := (((hasDerivAt_id t).const_sub 1).pow 2).div (hasDerivAt_id t) ht0.ne'
  have hμ : 0 ≤ (1 - t) ^ 2 / t := by positivity
  have hg := (i2P2Xi_hasDerivAt hμ).comp t (h := fun s => (1 - s) ^ 2 / s) dLambda
  have hv := i2P2Xi_deriv_value hp
  rw [show 1 - (1 - t) = t by ring, show 2 - (1 - t) = 1 + t by ring] at hv
  refine hg.congr_deriv ?_
  have hL1 := Li_two_inv_one_add ht
  have hL2 := Li_two_div_one_add ht
  rw [Li_two] at hL1 hL2
  rw [hv, hL1, hL2]
  simp only [id, Pi.pow_apply, Nat.cast_ofNat]
  have h1t : 1 - t ≠ 0 := by linarith
  have h2t : 1 + t ≠ 0 := by positivity
  field_simp [ht0.ne', h1t, h2t]
  ring

/-- The logarithm-squared moment in the ξ variable equals the trilogarithmic closed form. -/
theorem i2P2Xi_value {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ ξ in (0 : ℝ)..1, i2P2XiF ((1 - t) ^ 2 / t) ξ) = i2P2X t := by
  have hG1 : i2P2XiG ((1 - (1 : ℝ)) ^ 2 / 1) = 0 := by
    simp [i2P2XiG, i2P2XiF]
  have hX1 : i2P2X 1 = 0 := by
    simp only [i2P2X, log_one, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_mul,
      sub_zero, add_zero, Li₃_neg_one]
    ring
  change i2P2XiG ((1 - t) ^ 2 / t) = i2P2X t
  rcases ht.2.eq_or_lt with rfl | ht1
  · rw [hG1, hX1]
  have hLambda : ContinuousAt (fun s : ℝ => (1 - s) ^ 2 / s) 1 :=
    (continuousAt_const.sub continuousAt_id).pow 2 |>.div continuousAt_id one_ne_zero
  have hμ : 0 ≤ (1 - (1 : ℝ)) ^ 2 / 1 := by positivity
  have hG : ContinuousAt (fun s => i2P2XiG ((1 - s) ^ 2 / s)) 1 :=
    (i2P2Xi_hasDerivAt hμ).continuousAt.comp (f := fun s => (1 - s) ^ 2 / s) hLambda
  have hmap : MapsTo (fun s : ℝ => -s) (Icc 0 1) (Icc (-1) 1) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have c2 := continuousOn_Li₂.comp continuous_neg.continuousOn hmap
  have c3 := continuousOn_Li₃.comp continuous_neg.continuousOn hmap
  have cl : ContinuousWithinAt log (Icc 0 1) 1 :=
    (continuousAt_log one_ne_zero).continuousWithinAt
  have hc : ContinuousWithinAt i2P2X (Icc 0 1) 1 := by
    unfold ContinuousWithinAt i2P2X
    simpa only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, ← mul_assoc] using
      (((((cl.pow 3).const_mul (2 / 3)).const_sub (12 * zeta3)).sub
      ((cl.mul (c2 1 (right_mem_Icc.mpr zero_le_one))).const_mul 8)).add
      ((c3 1 (right_mem_Icc.mpr zero_le_one)).const_mul 16)).add (cl.const_mul (2 * π ^ 2 / 3))
  have hi : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hs : Tendsto (fun s : ℝ => s) (𝓝[<] (1 : ℝ)) (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ nhdsWithin_le_nhds
      (hi.mono fun _ h => Ioo_subset_Icc_self h)
  have hGl : Tendsto (fun s => i2P2XiG ((1 - s) ^ 2 / s)) (𝓝[<] (1 : ℝ))
      (𝓝 (i2P2XiG ((1 - (1 : ℝ)) ^ 2 / 1))) := hG.continuousWithinAt.tendsto
  have hXl := hc.tendsto.comp hs
  rw [hG1] at hGl
  rw [hX1] at hXl
  exact ParamHPL.eqOn_of_hasDerivAt_of_tendsto_right zero_lt_one
    (fun _ => i2P2XiG_comp_hasDerivAt) (fun _ => i2P2XiX_hasDerivAt)
    hGl hXl ⟨ht.1, ht1⟩

/-- The ξ integrand of the logarithm-squared moment is interval integrable. -/
theorem i2P2Xi_lint {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (i2P2XiF ((1 - t) ^ 2 / t)) volume 0 1 := by
  have := ht.1
  exact i2P2Xi_intervalIntegrable (by positivity)

end QED.ThreeLoopD
