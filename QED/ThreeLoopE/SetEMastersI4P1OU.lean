/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OBlk

/-!
# Set (e), master I₄: primitives of the upper part of the bracket

The bracket `QED.ThreeLoopE.i4TBr a c τ` is `(Up - Lo)/((1 + τ)(c + τ))` on `τ > τ₀`,
`τ₀ = -c²/((1 - a)(a + c))` (`QED.ThreeLoopE.i4OT0`). The upper part `Up = i4TUp a c τ` changes
form at `τ∞ = (a - c)/(1 - a)` (`QED.ThreeLoopE.i4OTi`), where `δ = a - c - (1 - a) τ` vanishes.
With `N = c + (1 - a) τ = (1 - a)(τ + c/(1 - a))` and `δ = (1 - a)(τ∞ - τ)`, partial fractions in
`τ` write `Up/((1 + τ)(c + τ))` as a combination of the blocks of
`QED.ThreeLoopE.SetEMastersI4P1OBlk`, and this file gives the primitives:

* `i4OFUf a c` on `(τ₀, τ∞)` (`δ > 0`), seventeen blocks, continuous on `[τ₀, τ∞]`;
* `i4OFUi a c` on `(τ∞, ∞)` (`δ ≤ 0`), three logarithms, tending to `0` at `∞`.

The partial fractions were generated and checked symbolically; the identities are verified here
by `field_simp; ring`.

## Main definitions

* `QED.ThreeLoopE.i4OT0`, `QED.ThreeLoopE.i4OTi`, `QED.ThreeLoopE.i4OFUf`,
  `QED.ThreeLoopE.i4OFUi`.

## Main results

* `QED.ThreeLoopE.i4O_pos`: `τ + 1, τ + c, τ + c/(1 - a) > 0` for `τ > τ₀`.
* `QED.ThreeLoopE.hasDerivAt_i4OFUf`, `QED.ThreeLoopE.hasDerivAt_i4OFUi`.
* `QED.ThreeLoopE.continuousOn_i4OFUf`, `QED.ThreeLoopE.tendsto_i4OFUi`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open QED.TwoLoop.UnitXClose QED.Polylog

namespace QED.ThreeLoopE

/-- `τ₀ = -c²/((1 - a)(a + c))`: the bracket vanishes for `τ ≤ τ₀`. -/
noncomputable def i4OT0 (a c : ℝ) : ℝ := -(c ^ 2 / ((1 - a) * (a + c)))

/-- `τ∞ = (a - c)/(1 - a)`: the zero of `δ`. -/
noncomputable def i4OTi (a c : ℝ) : ℝ := (a - c) / (1 - a)

theorem i4O_pos {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) (h0 : i4OT0 a c ≤ t) :
    0 < t + 1 ∧ 0 < t + c ∧ 0 < t + c / (1 - a) := by
  have hk : 0 < 1 - a := by linarith
  have hlt : c ^ 2 / ((1 - a) * (a + c)) < c := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (mul_pos ha hc) (show 0 < 1 - a - c by linarith)]
  have hc' : c ≤ c / (1 - a) := by rw [le_div_iff₀ hk]; nlinarith
  unfold i4OT0 at h0
  refine ⟨by linarith, by linarith, by linarith⟩

theorem i4OT0_lt_i4OTi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) :
    i4OT0 a c < i4OTi a c := by
  have hk : 0 < 1 - a := by linarith
  have e : i4OTi a c - i4OT0 a c = a ^ 2 / ((1 - a) * (a + c)) := by
    unfold i4OT0 i4OTi; field_simp; ring
  have : 0 < a ^ 2 / ((1 - a) * (a + c)) := by positivity
  linarith

theorem i4OT0_neg {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) : i4OT0 a c < 0 := by
  have hk : 0 < 1 - a := by linarith
  unfold i4OT0
  have : 0 < c ^ 2 / ((1 - a) * (a + c)) := by positivity
  linarith

/-- The primitive of the upper part on `(τ₀, τ∞)`. -/
noncomputable def i4OFUf (a c t : ℝ) : ℝ :=
  ((-1) / (a * (a - 1) * (a + c - 1))) * (i4OM (1) (c) t) +
  (1 / (a * c * (a - 1))) * (log (t + c) ^ 2 / 2) +
  ((-1) / (a * c * (a + c - 1))) * (i4OM (c / (1 - a)) (c) t) +
  (((-(log a * a)) - (2 * log a * c) + (2 * log a) + (3 * log (1 - c) * c) - (3 * log (1 - c)) - (6
    * c) + 6) / (a * (a - 1) * (c - 1) * (a + c - 1))) * (log (t + 1)) +
  (((-(log a * a * c)) + (3 * log (1 - c) * a * c) - (3 * log (1 - c) * a) - (3 * log (1 - c) * c) +
    (3 * log (1 - c)) - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a + c - 1))) * (log (t + c / (1 - a))) +
  (((-3) * log (1 - c) * (c - 1)) / (a * c * (a - 1))) * (-(1 / (t + c))) +
  (((2 * log a * a * c ^ 2) - (log a * a * c) - (3 * log (1 - c) * a * c ^ 2) + (6 * log (1 - c) * a
    * c) - (3 * log (1 - c) * a) - (3 * log (1 - c) * c) + (3 * log (1 - c)) + (6 * a * c ^ 2) - (6
    * a * c)) / (a ^ 2 * c ^ 2 * (a - 1) * (c - 1))) * (log (t + c)) +
  ((-3) / (a * (a - 1) * (a + c - 1))) * (log (t + 1) ^ 2 / 2) +
  (((-3) * (a - 1) * (c - 1)) / (a ^ 2 * c ^ 2 * (a + c - 1))) * (i4OM (c / (1 - a)) (1) t) +
  (((3 * c) - 3) / (a * c * (a - 1))) * (i4OQ (c) (1) t) +
  (((3 * a * c) - (3 * a) + 3) / (a ^ 2 * c ^ 2 * (a - 1))) * (i4OM (c) (1) t) +
  (1 / (a * (a - 1) * (a + c - 1))) * (i4OR (1) (i4OTi a c) t) +
  ((-1) / (a * c * (a - 1))) * (i4OR (c) (i4OTi a c) t) +
  (1 / (a * c * (a + c - 1))) * (i4OR (c / (1 - a)) (i4OTi a c) t) +
  (1 / ((a - 1) * (c - 1) * (a + c - 1))) * (i4OM (1) (c / (1 - a)) t) +
  ((-1) / (a * c * (a - 1) * (c - 1))) * (i4OM (c) (c / (1 - a)) t) +
  ((-1) / (a * c * (a + c - 1))) * (log (t + c / (1 - a)) ^ 2 / 2)

/-- **The upper part on `(τ₀, τ∞)`.** -/
theorem hasDerivAt_i4OFUf {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (h0 : i4OT0 a c < t) (hw : t < i4OTi a c) :
    HasDerivAt (i4OFUf a c) (i4TUp a c t / ((1 + t) * (c + t))) t := by
  obtain ⟨hp1, hpc, hpN⟩ := i4O_pos ha hc hac h0.le
  have hQ : c ≠ 1 := by intro h; linarith
  have hd := ((((((((((((((((((hasDerivAt_i4OM hp1 hpc).const_mul (((-1) / (a * (a - 1) * (a + c -
    1)))))).add ((hasDerivAt_log_add_sq hpc).const_mul ((1 / (a * c * (a - 1)))))).add
    ((hasDerivAt_i4OM hpN hpc).const_mul (((-1) / (a * c * (a + c - 1)))))).add ((hasDerivAt_log_add
    hp1).const_mul ((((-(log a * a)) - (2 * log a * c) + (2 * log a) + (3 * log (1 - c) * c) - (3 *
    log (1 - c)) - (6 * c) + 6) / (a * (a - 1) * (c - 1) * (a + c - 1)))))).add ((hasDerivAt_log_add
    hpN).const_mul ((((-(log a * a * c)) + (3 * log (1 - c) * a * c) - (3 * log (1 - c) * a) - (3 *
    log (1 - c) * c) + (3 * log (1 - c)) - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a + c - 1)))))).add
    ((hasDerivAt_neg_inv_add hpc).const_mul ((((-3) * log (1 - c) * (c - 1)) / (a * c * (a -
    1)))))).add ((hasDerivAt_log_add hpc).const_mul ((((2 * log a * a * c ^ 2) - (log a * a * c) -
    (3 * log (1 - c) * a * c ^ 2) + (6 * log (1 - c) * a * c) - (3 * log (1 - c) * a) - (3 * log (1
    - c) * c) + (3 * log (1 - c)) + (6 * a * c ^ 2) - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a - 1) * (c -
    1)))))).add ((hasDerivAt_log_add_sq hp1).const_mul (((-3) / (a * (a - 1) * (a + c - 1)))))).add
    ((hasDerivAt_i4OM hpN hp1).const_mul ((((-3) * (a - 1) * (c - 1)) / (a ^ 2 * c ^ 2 * (a + c -
    1)))))).add ((hasDerivAt_i4OQ hpc hp1 hQ).const_mul ((((3 * c) - 3) / (a * c * (a - 1)))))).add
    ((hasDerivAt_i4OM hpc hp1).const_mul ((((3 * a * c) - (3 * a) + 3) / (a ^ 2 * c ^ 2 * (a -
    1)))))).add ((hasDerivAt_i4OR hp1 hw).const_mul ((1 / (a * (a - 1) * (a + c - 1)))))).add
    ((hasDerivAt_i4OR hpc hw).const_mul (((-1) / (a * c * (a - 1)))))).add ((hasDerivAt_i4OR hpN
    hw).const_mul ((1 / (a * c * (a + c - 1)))))).add ((hasDerivAt_i4OM hp1 hpN).const_mul ((1 / ((a
    - 1) * (c - 1) * (a + c - 1)))))).add ((hasDerivAt_i4OM hpc hpN).const_mul (((-1) / (a * c * (a
    - 1) * (c - 1)))))).add ((hasDerivAt_log_add_sq hpN).const_mul (((-1) / (a * c * (a + c - 1)))))
  refine hd.congr_deriv ?_
  have hk : 0 < 1 - a := by linarith
  have hδw : 0 < i4OTi a c - t := by linarith
  have eδ : i4TDel a c t = (1 - a) * (i4OTi a c - t) := by
    unfold i4TDel i4OTi; field_simp
  have eN : i4TNt a c t = (1 - a) * (t + c / (1 - a)) := by
    unfold i4TNt; field_simp; ring
  have hδ : 0 < i4TDel a c t := by rw [eδ]; positivity
  have lδ : log (i4TDel a c t) = log (1 - a) + log (i4OTi a c - t) := by
    rw [eδ, log_mul hk.ne' hδw.ne']
  have lN : log (i4TNt a c t / ((1 - a) * a)) = log (t + c / (1 - a)) - log a := by
    rw [eN, show (1 - a) * (t + c / (1 - a)) / ((1 - a) * a) = (t + c / (1 - a)) / a by
      field_simp, log_div hpN.ne' ha.ne']
  unfold i4TUp
  rw [ite_eq_left_iff.2 (fun h => absurd hδ h), lδ, lN]
  unfold i4TAt i4TDel
  rw [eN, add_comm c t, add_comm 1 t]
  generalize log (t + c) = L₁
  generalize log (t + 1) = L₂
  generalize log (t + c / (1 - a)) = L₃
  generalize log (i4OTi a c - t) = L₄
  generalize log a = L₅
  generalize log (1 - a) = L₆
  generalize log (1 - c) = L₇
  have h1 : a - 1 ≠ 0 := by intro h; linarith
  have h2 : c - 1 ≠ 0 := by intro h; linarith
  have h3 : a + c - 1 ≠ 0 := by intro h; linarith
  have hc' : c = (1 - a) * (t + c / (1 - a) - t) := by field_simp; ring
  generalize t + c / (1 - a) = n at hpN hc' ⊢
  have hn : n ≠ 0 := hpN.ne'
  field_simp
  subst hc'
  ring

/-- The primitive of the upper part on `(τ∞, ∞)`. -/
noncomputable def i4OFUi (a c t : ℝ) : ℝ :=
  ((-log (1 - a)) / ((a - 1) * (c - 1) * (a + c - 1))) * (log (t + 1)) +
  (log (1 - a) / (a * c * (a - 1) * (c - 1))) * (log (t + c)) +
  (log (1 - a) / (a * c * (a + c - 1))) * (log (t + c / (1 - a)))

/-- **The upper part on `(τ∞, ∞)`.** -/
theorem hasDerivAt_i4OFUi {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (h0 : i4OT0 a c < t) (hw : i4OTi a c < t) :
    HasDerivAt (i4OFUi a c) (i4TUp a c t / ((1 + t) * (c + t))) t := by
  obtain ⟨hp1, hpc, hpN⟩ := i4O_pos ha hc hac h0.le
  have hd := ((((hasDerivAt_log_add hp1).const_mul (((-log (1 - a)) / ((a - 1) * (c - 1) * (a + c -
    1)))))).add ((hasDerivAt_log_add hpc).const_mul ((log (1 - a) / (a * c * (a - 1) * (c -
    1)))))).add ((hasDerivAt_log_add hpN).const_mul ((log (1 - a) / (a * c * (a + c - 1)))))
  refine hd.congr_deriv ?_
  have hk : 0 < 1 - a := by linarith
  have eδ : i4TDel a c t = (1 - a) * (i4OTi a c - t) := by
    unfold i4TDel i4OTi; field_simp
  have eN : i4TNt a c t = (1 - a) * (t + c / (1 - a)) := by
    unfold i4TNt; field_simp; ring
  have hδ : ¬ 0 < i4TDel a c t := by
    rw [eδ]; push Not; exact mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)
  unfold i4TUp
  rw [ite_eq_right_iff.2 (fun h => absurd h hδ), eN, add_comm c t, add_comm 1 t]
  have h1 : a - 1 ≠ 0 := by intro h; linarith
  have h2 : c - 1 ≠ 0 := by intro h; linarith
  have h3 : a + c - 1 ≠ 0 := by intro h; linarith
  have hc' : c = (1 - a) * (t + c / (1 - a) - t) := by field_simp; ring
  generalize t + c / (1 - a) = n at hpN hc' ⊢
  have hn : n ≠ 0 := hpN.ne'
  field_simp
  subst hc'
  ring

/-- `i4OFUf a c` is continuous on `[τ₀, τ∞]`. -/
theorem continuousOn_i4OFUf {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) :
    ContinuousOn (i4OFUf a c) (Icc (i4OT0 a c) (i4OTi a c)) := by
  have hT := i4OT0_lt_i4OTi ha hc hac
  obtain ⟨hq1, hqc, hqN⟩ := i4O_pos ha hc hac le_rfl
  have hQ : c ≠ 1 := by intro h; linarith
  intro t ht
  obtain ⟨hp1, hpc, hpN⟩ := i4O_pos ha hc hac ht.1
  exact (((((((((((((((((continuousWithinAt_const.mul (hasDerivAt_i4OM hp1
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_log_add_sq
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_i4OM hpN
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_log_add
    hp1).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_log_add
    hpN).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_neg_inv_add
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_log_add
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_log_add_sq
    hp1).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_i4OM hpN
    hp1).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_i4OQ hpc
    hp1 hQ).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_i4OM hpc
    hp1).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (continuousOn_i4OR hq1
    hT t ht))).add (continuousWithinAt_const.mul (continuousOn_i4OR hqc hT t ht))).add
    (continuousWithinAt_const.mul (continuousOn_i4OR hqN hT t ht))).add
    (continuousWithinAt_const.mul (hasDerivAt_i4OM hp1 hpN).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_i4OM hpc hpN).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_log_add_sq hpN).continuousAt.continuousWithinAt)

/-- `i4OFUi a c` is continuous on `[τ₀, ∞)`. -/
theorem continuousOn_i4OFUi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) :
    ContinuousOn (i4OFUi a c) (Ici (i4OT0 a c)) := by
  intro t ht
  obtain ⟨hp1, hpc, hpN⟩ := i4O_pos ha hc hac ht
  exact (((continuousWithinAt_const.mul (hasDerivAt_log_add
    hp1).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_log_add
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_log_add
    hpN).continuousAt.continuousWithinAt)

/-- **`i4OFUi a c τ → 0` as `τ → ∞`**: the three coefficients sum to `0`. -/
theorem tendsto_i4OFUi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) :
    Tendsto (i4OFUi a c) atTop (𝓝 0) := by
  have h1 : a - 1 ≠ 0 := by intro h; linarith
  have h2 : c - 1 ≠ 0 := by intro h; linarith
  have h3 : a + c - 1 ≠ 0 := by intro h; linarith
  set C₂ := (log (1 - a) / (a * c * (a - 1) * (c - 1))) with hC₂
  set C₃ := (log (1 - a) / (a * c * (a + c - 1))) with hC₃
  have e : i4OFUi a c = fun t => C₂ * (log (t + c) - log (t + 1)) +
      C₃ * (log (t + c / (1 - a)) - log (t + 1)) := by
    funext t; unfold i4OFUi; rw [hC₂, hC₃]; field_simp; ring
  rw [e]
  have := ((i4O_tendsto_log_sub (v := c) (w := 1)).const_mul C₂).add
    ((i4O_tendsto_log_sub (v := c / (1 - a)) (w := 1)).const_mul C₃)
  simpa using this

end QED.ThreeLoopE

end
