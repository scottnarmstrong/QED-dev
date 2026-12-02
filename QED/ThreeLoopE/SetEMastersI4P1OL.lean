/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OU

/-!
# Set (e), master I₄: primitives of the lower part of the bracket

The lower part `Lo = i4TLo a c τ` of the bracket `QED.ThreeLoopE.i4TBr a c τ` changes form at
`τ = 0`. As for the upper part (`QED.ThreeLoopE.SetEMastersI4P1OU`), partial fractions in `τ`
write `Lo/((1 + τ)(c + τ))` as a combination of the blocks of
`QED.ThreeLoopE.SetEMastersI4P1OBlk`, with `log (-τ) = log (0 - τ)` handled by `i4OR · 0`:

* `i4OFLn a c` on `(τ₀, 0)`, twelve blocks, continuous on `[τ₀, 0]`;
* `i4OFLp a c` on `(0, ∞)`, fourteen blocks, tending to `0` at `∞`: the coefficients of
  `log² (τ + v)/2` and of `log (τ + v)` each sum to `0`, so the primitive is a combination of
  `log² (τ + v)/2 - log² (τ + 1)/2`, `log (τ + v) - log (τ + 1)`, `dilogI ((v - u)/(τ + v))`,
  `1/(τ + v)` and `i4OQ`, each tending to `0`.

## Main definitions

* `QED.ThreeLoopE.i4OFLn`, `QED.ThreeLoopE.i4OFLp`.

## Main results

* `QED.ThreeLoopE.hasDerivAt_i4OFLn`, `QED.ThreeLoopE.hasDerivAt_i4OFLp`.
* `QED.ThreeLoopE.continuousOn_i4OFLn`, `QED.ThreeLoopE.continuousOn_i4OFLp`,
  `QED.ThreeLoopE.tendsto_i4OFLp`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open QED.TwoLoop.UnitXClose QED.Polylog

namespace QED.ThreeLoopE

/-- The primitive of the lower part on `(τ₀, 0)`. -/
noncomputable def i4OFLn (a c t : ℝ) : ℝ :=
  (1 / (c * (a - 1) * (c - 1))) * (i4OM (1) (c) t) +
  ((-1) / (c * (a - 1) * (c - 1))) * (log (t + c) ^ 2 / 2) +
  (((2 * log c * a) + (log c * c) - (2 * log c) - (3 * log (1 - c) * a) - (3 * log (1 - c) * c) +
    (3 * log (1 - c)) + (6 * a) + (6 * c) - 6) / (c * (a - 1) * (c - 1) * (a + c - 1))) * (log (t
    + 1)) +
  (log c / (a * c * (a + c - 1))) * (log (t + c / (1 - a))) +
  ((3 * log (1 - c)) / (c * (a - 1))) * (-(1 / (t + c))) +
  ((((-2) * log c * a) + log c + (3 * log (1 - c) * a) - (6 * a)) / (a * c * (a - 1) * (c - 1)))
    * (log (t + c)) +
  (3 / (c * (a - 1) * (c - 1))) * (log (t + 1) ^ 2 / 2) +
  ((-3) / (c * (a - 1))) * (i4OQ (c) (1) t) +
  ((-3) / (c * (a - 1) * (c - 1))) * (i4OM (c) (1) t) +
  ((-1) / (c * (c - 1) * (a + c - 1))) * (i4OR (1) (0) t) +
  (1 / (a * c * (c - 1))) * (i4OR (c) (0) t) +
  ((-1) / (a * c * (a + c - 1))) * (i4OR (c / (1 - a)) (0) t)

/-- **The lower part on `(τ₀, 0)`.** -/
theorem hasDerivAt_i4OFLn {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (h0 : i4OT0 a c < t) (hw : t < 0) :
    HasDerivAt (i4OFLn a c) (i4TLo a c t / ((1 + t) * (c + t))) t := by
  obtain ⟨hp1, hpc, hpN⟩ := i4O_pos ha hc hac h0.le
  have hQ : c ≠ 1 := by intro h; linarith
  have hd := (((((((((((((hasDerivAt_i4OM hp1 hpc).const_mul ((1 / (c * (a - 1) * (c -
    1)))))).add ((hasDerivAt_log_add_sq hpc).const_mul (((-1) / (c * (a - 1) * (c - 1)))))).add
    ((hasDerivAt_log_add hp1).const_mul ((((2 * log c * a) + (log c * c) - (2 * log c) - (3 * log
    (1 - c) * a) - (3 * log (1 - c) * c) + (3 * log (1 - c)) + (6 * a) + (6 * c) - 6) / (c * (a -
    1) * (c - 1) * (a + c - 1)))))).add ((hasDerivAt_log_add hpN).const_mul ((log c / (a * c * (a
    + c - 1)))))).add ((hasDerivAt_neg_inv_add hpc).const_mul (((3 * log (1 - c)) / (c * (a -
    1)))))).add ((hasDerivAt_log_add hpc).const_mul (((((-2) * log c * a) + log c + (3 * log (1 -
    c) * a) - (6 * a)) / (a * c * (a - 1) * (c - 1)))))).add ((hasDerivAt_log_add_sq
    hp1).const_mul ((3 / (c * (a - 1) * (c - 1)))))).add ((hasDerivAt_i4OQ hpc hp1 hQ).const_mul
    (((-3) / (c * (a - 1)))))).add ((hasDerivAt_i4OM hpc hp1).const_mul (((-3) / (c * (a - 1) *
    (c - 1)))))).add ((hasDerivAt_i4OR hp1 hw).const_mul (((-1) / (c * (c - 1) * (a + c -
    1)))))).add ((hasDerivAt_i4OR hpc hw).const_mul ((1 / (a * c * (c - 1)))))).add
    ((hasDerivAt_i4OR hpN hw).const_mul (((-1) / (a * c * (a + c - 1)))))
  refine hd.congr_deriv ?_
  have hk : 0 < 1 - a := by linarith
  have eN : i4TNt a c t = (1 - a) * (t + c / (1 - a)) := by
    unfold i4TNt; field_simp; ring
  unfold i4TLo
  rw [ite_eq_left_iff.2 (fun h => absurd hw h)]
  unfold i4TAt
  rw [eN, add_comm c t, add_comm 1 t, zero_sub]
  generalize log (t + c) = L₁
  generalize log (t + 1) = L₂
  generalize log (-t) = L₄
  generalize log c = L₅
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

/-- The primitive of the lower part on `(0, ∞)`. -/
noncomputable def i4OFLp (a c t : ℝ) : ℝ :=
  (1 / ((a - 1) * (c - 1) * (a + c - 1))) * (i4OM (1) (c) t) +
  ((-1) / (a * c * (a - 1) * (c - 1))) * (log (t + c) ^ 2 / 2) +
  ((-1) / (a * c * (a + c - 1))) * (i4OM (c / (1 - a)) (c) t) +
  ((log (1 - a) - (3 * log (1 - c)) + 6) / ((a - 1) * (c - 1) * (a + c - 1))) * (log (t + 1)) +
  (((-(log (1 - a) * a * c)) + (3 * log (1 - c) * a * c) - (3 * log (1 - c) * a) - (3 * log (1 -
    c) * c) + (3 * log (1 - c)) - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a + c - 1))) * (log (t + c /
    (1 - a))) +
  ((3 * log (1 - c)) / (a * c * (a - 1))) * (-(1 / (t + c))) +
  (((-(log (1 - a) * a * c)) + (6 * log (1 - c) * a * c) - (3 * log (1 - c) * a) - (3 * log (1 -
    c) * c) + (3 * log (1 - c)) - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a - 1) * (c - 1))) * (log (t +
    c)) +
  (3 / ((a - 1) * (c - 1) * (a + c - 1))) * (log (t + 1) ^ 2 / 2) +
  (((-3) * (a - 1) * (c - 1)) / (a ^ 2 * c ^ 2 * (a + c - 1))) * (i4OM (c / (1 - a)) (1) t) +
  ((-3) / (a * c * (a - 1))) * (i4OQ (c) (1) t) +
  ((((-6) * a * c) + (3 * a) + (3 * c) - 3) / (a ^ 2 * c ^ 2 * (a - 1) * (c - 1))) * (i4OM (c)
    (1) t) +
  (1 / ((a - 1) * (c - 1) * (a + c - 1))) * (i4OM (1) (c / (1 - a)) t) +
  ((-1) / (a * c * (a - 1) * (c - 1))) * (i4OM (c) (c / (1 - a)) t) +
  ((-1) / (a * c * (a + c - 1))) * (log (t + c / (1 - a)) ^ 2 / 2)

/-- **The lower part on `(0, ∞)`.** -/
theorem hasDerivAt_i4OFLp {a c t : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (hw : 0 < t) :
    HasDerivAt (i4OFLp a c) (i4TLo a c t / ((1 + t) * (c + t))) t := by
  have h0 : i4OT0 a c ≤ t := le_trans (i4OT0_neg ha hc hac).le hw.le
  obtain ⟨hp1, hpc, hpN⟩ := i4O_pos ha hc hac h0
  have hQ : c ≠ 1 := by intro h; linarith
  have hd := (((((((((((((((hasDerivAt_i4OM hp1 hpc).const_mul ((1 / ((a - 1) * (c - 1) * (a + c
    - 1)))))).add ((hasDerivAt_log_add_sq hpc).const_mul (((-1) / (a * c * (a - 1) * (c -
    1)))))).add ((hasDerivAt_i4OM hpN hpc).const_mul (((-1) / (a * c * (a + c - 1)))))).add
    ((hasDerivAt_log_add hp1).const_mul (((log (1 - a) - (3 * log (1 - c)) + 6) / ((a - 1) * (c -
    1) * (a + c - 1)))))).add ((hasDerivAt_log_add hpN).const_mul ((((-(log (1 - a) * a * c)) +
    (3 * log (1 - c) * a * c) - (3 * log (1 - c) * a) - (3 * log (1 - c) * c) + (3 * log (1 - c))
    - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a + c - 1)))))).add ((hasDerivAt_neg_inv_add
    hpc).const_mul (((3 * log (1 - c)) / (a * c * (a - 1)))))).add ((hasDerivAt_log_add
    hpc).const_mul ((((-(log (1 - a) * a * c)) + (6 * log (1 - c) * a * c) - (3 * log (1 - c) *
    a) - (3 * log (1 - c) * c) + (3 * log (1 - c)) - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a - 1) * (c
    - 1)))))).add ((hasDerivAt_log_add_sq hp1).const_mul ((3 / ((a - 1) * (c - 1) * (a + c -
    1)))))).add ((hasDerivAt_i4OM hpN hp1).const_mul ((((-3) * (a - 1) * (c - 1)) / (a ^ 2 * c ^
    2 * (a + c - 1)))))).add ((hasDerivAt_i4OQ hpc hp1 hQ).const_mul (((-3) / (a * c * (a -
    1)))))).add ((hasDerivAt_i4OM hpc hp1).const_mul (((((-6) * a * c) + (3 * a) + (3 * c) - 3) /
    (a ^ 2 * c ^ 2 * (a - 1) * (c - 1)))))).add ((hasDerivAt_i4OM hp1 hpN).const_mul ((1 / ((a -
    1) * (c - 1) * (a + c - 1)))))).add ((hasDerivAt_i4OM hpc hpN).const_mul (((-1) / (a * c * (a
    - 1) * (c - 1)))))).add ((hasDerivAt_log_add_sq hpN).const_mul (((-1) / (a * c * (a + c -
    1)))))
  refine hd.congr_deriv ?_
  have hk : 0 < 1 - a := by linarith
  have eN : i4TNt a c t = (1 - a) * (t + c / (1 - a)) := by
    unfold i4TNt; field_simp; ring
  have lN : log (i4TNt a c t) = log (1 - a) + log (t + c / (1 - a)) := by
    rw [eN, log_mul hk.ne' hpN.ne']
  unfold i4TLo
  rw [ite_eq_right_iff.2 (fun h => absurd h (not_lt.2 hw.le)), lN]
  unfold i4TAt
  rw [eN, add_comm c t, add_comm 1 t]
  generalize log (t + c) = L₁
  generalize log (t + 1) = L₂
  generalize log (t + c / (1 - a)) = L₃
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

/-- `i4OFLn a c` is continuous on `[τ₀, 0]`. -/
theorem continuousOn_i4OFLn {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) :
    ContinuousOn (i4OFLn a c) (Icc (i4OT0 a c) 0) := by
  have hT := i4OT0_neg ha hc hac
  obtain ⟨hq1, hqc, hqN⟩ := i4O_pos ha hc hac le_rfl
  have hQ : c ≠ 1 := by intro h; linarith
  intro t ht
  obtain ⟨hp1, hpc, hpN⟩ := i4O_pos ha hc hac ht.1
  exact ((((((((((((continuousWithinAt_const.mul (hasDerivAt_i4OM hp1
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul
    (hasDerivAt_log_add_sq hpc).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_log_add hp1).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_log_add hpN).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_neg_inv_add
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_log_add
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul
    (hasDerivAt_log_add_sq hp1).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_i4OQ hpc hp1
    hQ).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_i4OM hpc
    hp1).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (continuousOn_i4OR
    hq1 hT t ht))).add (continuousWithinAt_const.mul (continuousOn_i4OR hqc hT t ht))).add
    (continuousWithinAt_const.mul (continuousOn_i4OR hqN hT t ht))

/-- `i4OFLp a c` is continuous on `[τ₀, ∞)`. -/
theorem continuousOn_i4OFLp {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) :
    ContinuousOn (i4OFLp a c) (Ici (i4OT0 a c)) := by
  have hQ : c ≠ 1 := by intro h; linarith
  intro t ht
  obtain ⟨hp1, hpc, hpN⟩ := i4O_pos ha hc hac ht
  exact ((((((((((((((continuousWithinAt_const.mul (hasDerivAt_i4OM hp1
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul
    (hasDerivAt_log_add_sq hpc).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_i4OM hpN hpc).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_log_add hp1).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_log_add hpN).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_neg_inv_add
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_log_add
    hpc).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul
    (hasDerivAt_log_add_sq hp1).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_i4OM hpN hp1).continuousAt.continuousWithinAt)).add
    (continuousWithinAt_const.mul (hasDerivAt_i4OQ hpc hp1
    hQ).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_i4OM hpc
    hp1).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_i4OM hp1
    hpN).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul (hasDerivAt_i4OM hpc
    hpN).continuousAt.continuousWithinAt)).add (continuousWithinAt_const.mul
    (hasDerivAt_log_add_sq hpN).continuousAt.continuousWithinAt)

/-- **`i4OFLp a c τ → 0` as `τ → ∞`.** -/
theorem tendsto_i4OFLp {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) :
    Tendsto (i4OFLp a c) atTop (𝓝 0) := by
  have hcN : 0 < c / (1 - a) := div_pos hc (by linarith)
  have h1 : a - 1 ≠ 0 := by intro h; linarith
  have h2 : c - 1 ≠ 0 := by intro h; linarith
  have h3 : a + c - 1 ≠ 0 := by intro h; linarith
  have e : i4OFLp a c = fun t =>
    (1 / ((a - 1) * (c - 1) * (a + c - 1))) * dilogI ((1 - c) / (t + 1)) +
    ((-1) / (a * c * (a + c - 1))) * dilogI ((c / (1 - a) - c) / (t + c / (1 - a))) +
    ((3 * log (1 - c)) / (a * c * (a - 1))) * (-(1 / (t + c))) +
    (((-3) * (a - 1) * (c - 1)) / (a ^ 2 * c ^ 2 * (a + c - 1))) * dilogI ((c / (1 - a) - 1) / (t
      + c / (1 - a))) +
    ((-3) / (a * c * (a - 1))) * i4OQ (c) (1) t +
    ((((-6) * a * c) + (3 * a) + (3 * c) - 3) / (a ^ 2 * c ^ 2 * (a - 1) * (c - 1))) * dilogI ((c
      - 1) / (t + c)) +
    (1 / ((a - 1) * (c - 1) * (a + c - 1))) * dilogI ((1 - c / (1 - a)) / (t + 1)) +
    ((-1) / (a * c * (a - 1) * (c - 1))) * dilogI ((c - c / (1 - a)) / (t + c)) +
    ((((-8) * a * c) + (3 * a) + (3 * c) - 3) / (a ^ 2 * c ^ 2 * (a - 1) * (c - 1))) * (log (t +
      c) ^ 2 / 2 - log (t + 1) ^ 2 / 2) +
    (((-(log (1 - a) * a * c)) + (6 * log (1 - c) * a * c) - (3 * log (1 - c) * a) - (3 * log (1
      - c) * c) + (3 * log (1 - c)) - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a - 1) * (c - 1))) * (log
      (t + c) - log (t + 1)) +
    ((((-5) * a * c) + (3 * a) + (3 * c) - 3) / (a ^ 2 * c ^ 2 * (a + c - 1))) * (log (t + c / (1
      - a)) ^ 2 / 2 - log (t + 1) ^ 2 / 2) +
    (((-(log (1 - a) * a * c)) + (3 * log (1 - c) * a * c) - (3 * log (1 - c) * a) - (3 * log (1
      - c) * c) + (3 * log (1 - c)) - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a + c - 1))) * (log (t + c
      / (1 - a)) - log (t + 1)) := by
    funext t; unfold i4OFLp i4OM
    generalize log (t + 1) = L₂
    field_simp
    ring
  rw [e]
  have := (((((((((((((i4O_tendsto_dilogI (v := 1) (u := c)).const_mul (1 / ((a - 1) * (c - 1) *
    (a + c - 1))))).add ((i4O_tendsto_dilogI (v := c / (1 - a)) (u := c)).const_mul ((-1) / (a *
    c * (a + c - 1))))).add ((i4O_tendsto_neg_inv (v := c)).const_mul ((3 * log (1 - c)) / (a * c
    * (a - 1))))).add ((i4O_tendsto_dilogI (v := c / (1 - a)) (u := 1)).const_mul (((-3) * (a -
    1) * (c - 1)) / (a ^ 2 * c ^ 2 * (a + c - 1))))).add ((i4O_tendsto_i4OQ (v := c) (u :=
    1)).const_mul ((-3) / (a * c * (a - 1))))).add ((i4O_tendsto_dilogI (v := c) (u :=
    1)).const_mul ((((-6) * a * c) + (3 * a) + (3 * c) - 3) / (a ^ 2 * c ^ 2 * (a - 1) * (c -
    1))))).add ((i4O_tendsto_dilogI (v := 1) (u := c / (1 - a))).const_mul (1 / ((a - 1) * (c -
    1) * (a + c - 1))))).add ((i4O_tendsto_dilogI (v := c) (u := c / (1 - a))).const_mul ((-1) /
    (a * c * (a - 1) * (c - 1))))).add ((i4O_tendsto_log_sq_sub (v := c) (w := 1) hc
    one_pos).const_mul ((((-8) * a * c) + (3 * a) + (3 * c) - 3) / (a ^ 2 * c ^ 2 * (a - 1) * (c
    - 1))))).add ((i4O_tendsto_log_sub (v := c) (w := 1)).const_mul (((-(log (1 - a) * a * c)) +
    (6 * log (1 - c) * a * c) - (3 * log (1 - c) * a) - (3 * log (1 - c) * c) + (3 * log (1 - c))
    - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a - 1) * (c - 1))))).add ((i4O_tendsto_log_sq_sub (v := c
    / (1 - a)) (w := 1) hcN one_pos).const_mul ((((-5) * a * c) + (3 * a) + (3 * c) - 3) / (a ^ 2
    * c ^ 2 * (a + c - 1))))).add ((i4O_tendsto_log_sub (v := c / (1 - a)) (w := 1)).const_mul
    (((-(log (1 - a) * a * c)) + (3 * log (1 - c) * a * c) - (3 * log (1 - c) * a) - (3 * log (1
    - c) * c) + (3 * log (1 - c)) - (6 * a * c)) / (a ^ 2 * c ^ 2 * (a + c - 1))))
  simpa using this

end QED.ThreeLoopE

end
