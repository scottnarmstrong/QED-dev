/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeGauge

/-!
# The Euclidean photon momentum as a function of the photon's Feynman parameter

At fixed weights of the electron lines the denominator of a two-loop polarization graph is a
multiple of `u + L`, where `u` is the squared photon mass and `L` depends on the last Feynman
parameter `y` through `Y y² - (N + G L) y + L = 0`. Here `N ≥ 1`, `0 < G` and `0 ≤ Y ≤ (N - 1) G`.
This file studies the smaller root `root N G Y L` of this equation as a function of `L > 0`: it is
smooth and increasing and maps `(0, ∞)` onto `(0, 1 / G)`.

`shiftParam a N Y` is the corresponding electron fraction `r ∈ (0, 1)` of the inner loop, with
`y = r / (a (1 - a r))` and `G = a (1 - a)`; `integral_shift` and `integrable_shift` are the change
of variables from `r` to `L`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The square root of the discriminant of `Y y² - (N + G L) y + L`. -/
def gap (N G Y L : ℝ) : ℝ := √((N + G * L) ^ 2 - 4 * Y * L)

/-- The smaller root of `Y y² - (N + G L) y + L`. -/
def root (N G Y L : ℝ) : ℝ := 2 * L / (N + G * L + gap N G Y L)

/-- The conditions on the coefficients. -/
structure Admissible (N G Y : ℝ) : Prop where
  pos : 0 < G
  nonneg : 0 ≤ Y
  le : Y ≤ (N - 1) * G

namespace Admissible

variable {N G Y L : ℝ} (h : Admissible N G Y)
include h

theorem one_le : 1 ≤ N := by
  by_contra hN
  have := h.le
  nlinarith [h.pos, h.nonneg, mul_pos h.pos (show 0 < 1 - N by linarith)]

theorem disc (hL : 0 ≤ L) : N + G * L ≤ (N + G * L) ^ 2 - 4 * Y * L := by
  have h1 := mul_le_mul_of_nonneg_right h.le hL
  have h2 := h.one_le
  have h3 := mul_nonneg h.pos.le hL
  nlinarith [sq_nonneg (N - 1 - G * L)]

theorem den_ge (hL : 0 ≤ L) : 1 ≤ N + G * L := by
  have := mul_nonneg h.pos.le hL
  linarith [h.one_le]

theorem gap_sq (hL : 0 ≤ L) : gap N G Y L ^ 2 = (N + G * L) ^ 2 - 4 * Y * L :=
  Real.sq_sqrt (zero_le_one.trans ((h.den_ge hL).trans (h.disc hL)))

theorem gap_ge (hL : 0 ≤ L) : 1 ≤ gap N G Y L := by
  rw [gap, Real.one_le_sqrt]
  exact (h.den_ge hL).trans (h.disc hL)

theorem gap_pos (hL : 0 ≤ L) : 0 < gap N G Y L := zero_lt_one.trans_le (h.gap_ge hL)

theorem root_nonneg (hL : 0 ≤ L) : 0 ≤ root N G Y L :=
  div_nonneg (by linarith) (by linarith [h.den_ge hL, h.gap_pos hL])

theorem root_pos (hL : 0 < L) : 0 < root N G Y L :=
  div_pos (by linarith) (by linarith [h.den_ge hL.le, h.gap_pos hL.le])

theorem root_eq (hL : 0 ≤ L) :
    Y * root N G Y L ^ 2 - (N + G * L) * root N G Y L + L = 0 := by
  have h1 := h.gap_sq hL
  have h2 : N + G * L + gap N G Y L ≠ 0 := by linarith [h.den_ge hL, h.gap_pos hL]
  rw [root]
  generalize gap N G Y L = g at h1 h2 ⊢
  generalize N + G * L = W at h1 h2 ⊢
  field_simp
  linear_combination L * h1

theorem root_gap (hL : 0 ≤ L) : 2 * Y * root N G Y L = N + G * L - gap N G Y L := by
  have h1 := h.gap_sq hL
  have h2 : N + G * L + gap N G Y L ≠ 0 := by linarith [h.den_ge hL, h.gap_pos hL]
  rw [root]
  generalize gap N G Y L = g at h1 h2 ⊢
  generalize N + G * L = W at h1 h2 ⊢
  field_simp
  linear_combination h1

/-- The combination `L - Y y²` at the root. -/
theorem root_mul_gap (hL : 0 ≤ L) :
    root N G Y L * gap N G Y L = L - Y * root N G Y L ^ 2 := by
  linear_combination -h.root_eq hL + root N G Y L * h.root_gap hL

theorem sub_pos (hL : 0 < L) : 0 < L - Y * root N G Y L ^ 2 := by
  rw [← h.root_mul_gap hL.le]
  exact mul_pos (h.root_pos hL) (h.gap_pos hL.le)

theorem root_le (hL : 0 ≤ L) : root N G Y L ≤ 2 * L / (1 + G * L) := by
  have h3 := mul_nonneg h.pos.le hL
  exact div_le_div_of_nonneg_left (by linarith) (by linarith)
    (by linarith [h.one_le, h.gap_pos hL])

theorem mul_root_lt (hL : 0 ≤ L) : G * root N G Y L < 1 := by
  have h1 := h.gap_sq hL
  have h2 : 0 < N + G * L + gap N G Y L := by linarith [h.den_ge hL, h.gap_pos hL]
  rw [root, ← mul_div_assoc, div_lt_one h2]
  rcases le_or_gt (G * L) N with h3 | h3
  · linarith [h.gap_pos hL]
  · have h4 := mul_le_mul_of_nonneg_right h.le hL
    have h5 : (G * L - N) ^ 2 < gap N G Y L ^ 2 := by
      have := h.one_le
      nlinarith
    have := lt_of_pow_lt_pow_left₀ 2 (h.gap_pos hL).le h5
    linarith

theorem hasDerivAt_gap (hL : 0 < L) :
    HasDerivAt (gap N G Y) ((G * (N + G * L) - 2 * Y) / gap N G Y L) L := by
  have h1 : (N + G * L) ^ 2 - 4 * Y * L ≠ 0 := by
    linarith [h.disc hL.le, h.den_ge hL.le]
  have h2 : HasDerivAt (fun x => (N + G * x) ^ 2 - 4 * Y * x)
      (2 * (N + G * L) * G - 4 * Y) L := by
    have h3 : HasDerivAt (fun x => N + G * x) G L := by
      simpa using ((hasDerivAt_id L).const_mul G).const_add N
    have h4 : HasDerivAt (fun x => 4 * Y * x) (4 * Y) L := by
      simpa using (hasDerivAt_id L).const_mul (4 * Y)
    exact ((h3.fun_pow 2).fun_sub h4).congr_deriv (by push_cast; ring)
  refine (h2.sqrt h1).congr_deriv ?_
  rw [← gap]
  have := (h.gap_pos hL.le).ne'
  field_simp
  ring

theorem hasDerivAt_root (hL : 0 < L) :
    HasDerivAt (root N G Y) ((1 - G * root N G Y L) / gap N G Y L) L := by
  have hg := (h.gap_pos hL.le).ne'
  have h2 : N + G * L + gap N G Y L ≠ 0 := by linarith [h.den_ge hL.le, h.gap_pos hL.le]
  have h3 : HasDerivAt (fun x => N + G * x + gap N G Y x)
      (G + (G * (N + G * L) - 2 * Y) / gap N G Y L) L := by
    have h4 : HasDerivAt (fun x => N + G * x) G L := by
      simpa using ((hasDerivAt_id L).const_mul G).const_add N
    exact h4.add (h.hasDerivAt_gap hL)
  have h4 : HasDerivAt (fun x : ℝ => 2 * x) 2 L := by
    simpa using (hasDerivAt_id L).const_mul 2
  refine (h4.div h3 h2).congr_deriv ?_
  rw [root]
  have h1 := h.gap_sq hL.le
  field_simp
  linear_combination h1

theorem continuousOn_root : ContinuousOn (root N G Y) (Ioi 0) := fun _ hL =>
  (h.hasDerivAt_root hL).continuousAt.continuousWithinAt

theorem root_unique (hL : 0 < L) {y : ℝ} (h1 : Y * y ^ 2 - (N + G * L) * y + L = 0)
    (h2 : 2 * Y * y < N + G * L) : root N G Y L = y := by
  have h3 := h.root_eq hL.le
  have h4 := h.root_gap hL.le
  have h5 := h.gap_pos hL.le
  have h6 : (root N G Y L - y) * (N + G * L - Y * (root N G Y L + y)) = 0 := by
    linear_combination h1 - h3
  rcases mul_eq_zero.1 h6 with h7 | h7
  · linarith
  · nlinarith

/-- Every `y ∈ (0, 1 / G)` is the root at some `L > 0`. -/
theorem exists_root {y : ℝ} (hy : 0 < y) (hG : G * y < 1) :
    ∃ L, 0 < L ∧ root N G Y L = y := by
  have h1 : 0 < 1 - G * y := by linarith
  have hN := h.one_le
  have h0 : Y * y ≤ N - 1 := by
    have h2 := mul_le_mul_of_nonneg_right h.le hy.le
    nlinarith
  obtain ⟨L, e⟩ : ∃ L, L * (1 - G * y) = y * (N - Y * y) := ⟨_, div_mul_cancel₀ _ h1.ne'⟩
  have hpos : 0 < L := by
    have h2 : 0 < y * (N - Y * y) := mul_pos hy (by linarith)
    rw [← e] at h2
    exact pos_of_mul_pos_left h2 h1.le
  refine ⟨L, hpos, h.root_unique hpos ?_ ?_⟩
  · linear_combination e
  · have h3 : Y * y ≤ (N - 1) * (G * y) := by nlinarith [mul_le_mul_of_nonneg_right h.le hy.le]
    have h4 : Y * y ^ 2 < L := by
      by_contra hc
      have h5 : L * (1 - G * y) ≤ Y * y ^ 2 * (1 - G * y) :=
        mul_le_mul_of_nonneg_right (not_lt.1 hc) h1.le
      rw [e] at h5
      have h6 : N - Y * y ≤ Y * y * (1 - G * y) := by
        have : y * (N - Y * y) ≤ y * (Y * y * (1 - G * y)) := by nlinarith
        exact le_of_mul_le_mul_left this hy
      have h7 : Y * y * (1 - G * y) ≤ (N - 1) * (G * y) * (1 - G * y) :=
        mul_le_mul_of_nonneg_right h3 h1.le
      nlinarith [mul_nonneg (sub_nonneg.2 hN) (sq_nonneg (1 - G * y))]
    have h5 : 2 * Y * y * y < (N + G * L) * y := by nlinarith
    exact lt_of_mul_lt_mul_right h5 hy.le

end Admissible

/-! ### The electron fraction of the inner loop -/

/-- The electron fraction of the inner loop at the root. -/
def shiftParam (a N Y L : ℝ) : ℝ :=
  a * root N (a * (1 - a)) Y L / (1 + a ^ 2 * root N (a * (1 - a)) Y L)

/-- The derivative of `shiftParam` in `L`. -/
def shiftDeriv (a N Y L : ℝ) : ℝ :=
  a * (1 - a * (1 - a) * root N (a * (1 - a)) Y L) /
    ((1 + a ^ 2 * root N (a * (1 - a)) Y L) ^ 2 * gap N (a * (1 - a)) Y L)

section Shift

variable {a N Y : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (h : Admissible N (a * (1 - a)) Y)
include h

theorem hasDerivAt_shift {L : ℝ} (hL : 0 < L) :
    HasDerivAt (shiftParam a N Y) (shiftDeriv a N Y L) L := by
  have hq := h.root_nonneg hL.le
  have hg := (h.gap_pos hL.le).ne'
  have h1 : 1 + a ^ 2 * root N (a * (1 - a)) Y L ≠ 0 := by positivity
  have d := h.hasDerivAt_root hL
  refine ((d.const_mul a).div ((d.const_mul (a ^ 2)).const_add 1) h1).congr_deriv ?_
  rw [shiftDeriv]
  field_simp
  ring

include ha

theorem shiftDeriv_pos {L : ℝ} (hL : 0 < L) : 0 < shiftDeriv a N Y L := by
  have hq := h.root_nonneg hL.le
  have hg := h.gap_pos hL.le
  have := h.mul_root_lt hL.le
  have ha0 := ha.1
  exact div_pos (mul_pos ha.1 (by linarith)) (by positivity)

theorem injOn_shift : InjOn (shiftParam a N Y) (Ioi 0) := by
  have hm : StrictMonoOn (shiftParam a N Y) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun L hL => (hasDerivAt_shift h hL).continuousAt.continuousWithinAt) fun L hL => ?_
    rw [interior_Ioi] at hL
    rw [(hasDerivAt_shift h hL).deriv]
    exact shiftDeriv_pos ha h hL
  exact hm.injOn

theorem image_shift : shiftParam a N Y '' Ioi 0 = Ioo 0 1 := by
  have h1 : 0 < 1 - a := by linarith [ha.2]
  ext r
  constructor
  · rintro ⟨L, hL, rfl⟩
    have hq := h.root_pos hL
    have h2 := h.mul_root_lt (le_of_lt hL)
    have h3 : 0 < 1 + a ^ 2 * root N (a * (1 - a)) Y L := by positivity
    refine ⟨div_pos (mul_pos ha.1 hq) h3, ?_⟩
    rw [shiftParam, div_lt_one h3]
    linarith
  · intro hr
    have h2 : 0 < 1 - a * r := by nlinarith [ha.1, ha.2, hr.1, hr.2, mul_pos ha.1 hr.1]
    have ha0 := ha.1
    obtain ⟨L, hL, e⟩ := h.exists_root (y := r / (a * (1 - a * r)))
      (div_pos hr.1 (mul_pos ha.1 h2)) (by
        rw [← mul_div_assoc, div_lt_one (mul_pos ha.1 h2)]
        nlinarith [mul_pos ha.1 (sub_pos.2 hr.2)])
    refine ⟨L, hL, ?_⟩
    rw [shiftParam, e]
    field_simp
    ring

/-- **The change of variables from the electron fraction to the squared photon momentum.** -/
theorem integral_shift (g : ℝ → ℝ) :
    ∫ r in Ioo (0 : ℝ) 1, g r =
      ∫ L in Ioi (0 : ℝ), shiftDeriv a N Y L * g (shiftParam a N Y L) := by
  rw [← image_shift ha h, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun L hL => (hasDerivAt_shift h hL).hasDerivWithinAt) (injOn_shift ha h)]
  refine setIntegral_congr_fun measurableSet_Ioi fun L hL => ?_
  simp only [smul_eq_mul]
  rw [abs_of_pos (shiftDeriv_pos ha h hL)]

theorem integrable_shift (g : ℝ → ℝ) :
    IntegrableOn g (Ioo 0 1) ↔
      IntegrableOn (fun L => shiftDeriv a N Y L * g (shiftParam a N Y L)) (Ioi 0) := by
  conv_lhs => rw [← image_shift ha h]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun L hL => (hasDerivAt_shift h hL).hasDerivWithinAt) (injOn_shift ha h)]
  refine integrableOn_congr_fun (fun L hL => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [abs_of_pos (shiftDeriv_pos ha h hL)]

end Shift

end

end QED.FourLoop.DressedLoop.Bridge

end
