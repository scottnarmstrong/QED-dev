/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FarRelation
public import QED.FourLoop.SetThree.Num.SectorSlope
public import QED.FourLoop.SetThree.Num.StartMasters

/-!
# The start row for a large photon mass

`farRow` is the combination `K₇ + 54 K₄ - 48 K₅` of the functions of the closed system, written in
the masters: 14 masters with rational functions of `T` as coefficients. The masters `b₁` and `b₂`
cancel in it. `farRow_small`: for `d → 4` and then `T → ∞` it tends to zero. The only hypothesis is
that the master `w`, which does not depend on `T`, is bounded for `d → 4`.

* `b₁₆`, `b₁₈`, `b₁₉`, `b₂₃`, `b₂₄`, `b₂₇`, `b₄₁`, `M₈`, `S₂₁₂` and `Bt` tend to zero, and their
  coefficients are bounded;
* the coefficient of `b₂₅` grows like `T`, but `-b₂₅` is the derivative of `b₁₆`, so that `T b₂₅`
  tends to zero too;
* the coefficient of `V` grows like `T`, too. `V` and `L` are treated together (`fades_vacuum`).

`farLimit_of_row` gives the proposition `FarLimit` for a reduction whose row `far` has these
coefficients.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert Filter Topology
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-! ### The row -/

/-- The master `L = (T J(3,0) - J(0,3)) / (2 (d - 4))`. -/
noncomputable def farL : Comb :=
  [(fun d T => 2 * T / (d - 4), 1745525237353), (fun d _ => -2 / (d - 4), 1745525249638)]

/-- The master `w = (S₀ / R₀ - 1) / (d - 4) ^ 2`. -/
noncomputable def farW : Comb :=
  [(fun d _ => -((1 + (d - 4)) * (4 + 3 * (d - 4)) * (2 + 3 * (d - 4))) / (8 * (1 + 2 * (d - 4))),
      1745475770230),
    (fun d _ => -8 / (d - 4) ^ 2, 1745525249638)]

/-- **The start row for `T → ∞`**: the coefficients and the masters. -/
noncomputable def farRow : List ((ℝ → ℝ) × Comb) := [
  -- `b₁₆`, `b₂₅`
  (fun _ => -1 / 29568, [(fun _ _ => -1, 96240953207)]),
  (fun T => (1 - T) / 29568, [(fun _ _ => 1, 96240953223)]),
  -- `b₂₃`, `b₂₄`
  (fun T => (-1 / 14784 - T / 3696) / T, [(fun _ _ => 1, 96257730423)]),
  (fun T => (1 / 14784 - T / 14784) / T, [(fun _ _ => 1, 27521542007)]),
  -- `M₈`, `V`, `L`, `w`
  (fun T => (1 / 2112 - 19 * T / 29568) / T, [(fun _ _ => -2, 1814213138038)]),
  (fun T => 1 / 1232 - T / 4928, [(fun _ _ => -2, 1814213072518)]),
  (fun T => (-1 / 231 - T / 616) / T, farL),
  (fun T => 1 / (2112 * T), farW),
  -- `b₂₇`, `b₁₈`
  (fun _ => 1 / 924, [(fun _ _ => 1, 440611071608)]),
  (fun _ => 1 / 7392, [(fun _ _ => -1, 440342636152)]),
  -- `Bt`, `b₄₁`, `b₁₉`, `S₂₁₂`
  (fun T => (T / 1848 - 1 / 462) / T, [(fun _ _ => 2, 1745525245543)]),
  (fun _ => -1 / 7392, [(fun _ _ => 1, 27538192247)]),
  (fun _ => -1 / 14784, [(fun _ _ => -1, 27521410936)]),
  (fun _ => 1 / 14784, [(fun _ _ => -2, 1814196295558)])]

/-- The value of the row. -/
noncomputable def farVal (d T : ℝ) : ℝ := (farRow.map fun u => u.1 T * u.2.val prob d T).sum

/-! ### The single masters -/

theorem fades_b25 : Fades fun d t => (t : ℂ) * prob.value d t 96240953223 := by
  have h16 : Tame fun d t => far.value d t 206158989175 :=
    farOk3.famsOn.tame (r := 0) (by decide +kernel)
  have h25 : Tame fun d t => far.value d t 206158989191 :=
    farOk3.famsOn.tame (r := 1) (by decide +kernel)
  refine (h16.mul_decay h25 fun d t hd h0 ht => ?_).congr' ?_
  · have h := farOk3.famsOn.fams.hasDerivAt_value (κ := 206158989175) (i := 1) (by decide +kernel)
      (by decide +kernel) hd h0 ht
    have h2 : ((dgt 206158989175 1 : ℤ) - 6 : ℤ) = 1 := by decide +kernel
    rwa [h2, show 206158989175 + 16 ^ 1 = 206158989191 from rfl, Int.cast_one, one_mul] at h
  · filter_upwards [eventually_gt_atTop 0] with t ht
    filter_upwards [eventually_irr_pos] with d hd
    rw [value_far_b25 hd.1 hd.2 ht]

/-- The coefficients with a finite limit. -/
theorem tendsto_ratio (a b : ℝ) : Tendsto (fun t : ℝ => (a + b * t) / t) atTop (𝓝 b) := by
  have h1 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul a
  have h2 := h1.add_const b
  rw [mul_zero, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  field_simp

/-- The master `w` does not depend on `T`. -/
theorem farW_still {d t s : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) (hs : 0 < s) :
    farW.val prob d t = farW.val prob d s := by
  simp only [farW, Comb.val, labelVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [value_far_oneo hd h0 ht, value_far_oneo hd h0 hs, value_far_oneu hd h0 ht,
    value_far_oneu hd h0 hs, value_still (κ := 687194798455) (by decide +kernel) d t s,
    value_still (κ := 68719479193) (by decide +kernel) d t s]

theorem farL_eq {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    farL.val prob d t = (logM d t).re := by
  simp only [farL, Comb.val, labelVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [value_far_lu hd h0 ht, value_far_oneu hd h0 ht]
  have h1 : logM d t = ((2 * t / (d - 4) : ℝ) : ℂ) * far.value d t 2457 +
      ((-2 / (d - 4) : ℝ) : ℂ) * far.value d t 68719479193 := by
    rw [logM, tad, tadOne]
    push_cast
    ring
  rw [h1, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, add_zero]

/-! ### The limit -/

theorem toFour_le_irrFour : toFour ≤ irrFour := nhdsWithin_mono _ fun _ hd => irr_of_dims hd

/-- A label with a coefficient that has a limit. -/
theorem fades_term {κ : ℕ} (h : Tame fun d t => prob.value d t κ) (s : ℝ) {c : ℝ → ℝ} {a : ℝ}
    (hc : Tendsto c atTop (𝓝 a)) :
    Fades fun d t => (c t : ℂ) * ((s : ℂ) * prob.value d t κ) :=
  (h.fades.mul_coef (tendsto_const_nhds (x := s))).mul_coef hc

theorem ratio {a b : ℝ} {c : ℝ → ℝ} (h : ∀ t, c t = (a + b * t) / t) :
    Tendsto c atTop (𝓝 b) := (tendsto_ratio a b).congr fun t => (h t).symm

/-- The row without the master `w`, as a complex function. -/
noncomputable def farC (d t : ℝ) : ℂ :=
  ((-1 / 29568 : ℝ) : ℂ) * (((-1 : ℝ) : ℂ) * prob.value d t 96240953207) +
  (((1 - t) / 29568 / t : ℝ) : ℂ) * (t * prob.value d t 96240953223) +
  (((-1 / 14784 - t / 3696) / t : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * prob.value d t 96257730423) +
  (((1 / 14784 - t / 14784) / t : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * prob.value d t 27521542007) +
  (((1 / 2112 - 19 * t / 29568) / t : ℝ) : ℂ) * (((-2 : ℝ) : ℂ) * prob.value d t 1814213138038) +
  (((1 / 1232 - t / 4928 : ℝ) : ℂ) * (-2 * far.value d t 137438984329) +
    (((-1 / 231 - t / 616) / t : ℝ) : ℂ) * logM d t) +
  ((1 / 924 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * prob.value d t 440611071608) +
  ((1 / 7392 : ℝ) : ℂ) * (((-1 : ℝ) : ℂ) * prob.value d t 440342636152) +
  (((t / 1848 - 1 / 462) / t : ℝ) : ℂ) * (((2 : ℝ) : ℂ) * prob.value d t 1745525245543) +
  ((-1 / 7392 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * prob.value d t 27538192247) +
  ((-1 / 14784 : ℝ) : ℂ) * (((-1 : ℝ) : ℂ) * prob.value d t 27521410936) +
  ((1 / 14784 : ℝ) : ℂ) * (((-2 : ℝ) : ℂ) * prob.value d t 1814196295558)

theorem fades_farC : Fades farC := by
  have h25 := fades_b25.mul_coef (c := fun t => (1 - t) / 29568 / t)
    (ratio (a := 1 / 29568) (b := -1 / 29568) fun t => by ring)
  exact (((((((((((fades_term tame_b16 (-1) tendsto_const_nhds).add h25).add
    (fades_term tame_b23 1 (ratio (a := -1 / 14784) (b := -1 / 3696) fun t => by ring))).add
    (fades_term tame_b24 1 (ratio (a := 1 / 14784) (b := -1 / 14784) fun t => by ring))).add
    (fades_term tame_M8 (-2) (ratio (a := 1 / 2112) (b := -19 / 29568) fun t => by ring))).add
    fades_vacuum).add (fades_term tame_b27 1 tendsto_const_nhds)).add
    (fades_term tame_b18 (-1) tendsto_const_nhds)).add
    (fades_term tame_Bt 2 (ratio (a := -1 / 462) (b := 1 / 1848) fun t => by ring))).add
    (fades_term tame_b41 1 tendsto_const_nhds)).add
    (fades_term tame_b19 (-1) tendsto_const_nhds)).add
    (fades_term tame_S212 (-2) tendsto_const_nhds)

theorem farVal_eq {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    farVal d t = (farC d t).re + 1 / (2112 * t) * farW.val prob d t := by
  have h1 : (((1 - t) / 29568 / t : ℝ) : ℂ) * (t * prob.value d t 96240953223) =
      (((1 - t) / 29568 : ℝ) : ℂ) * prob.value d t 96240953223 := by
    have h2 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    push_cast
    field_simp
  have h3 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by push_cast; rfl
  rw [farC, h1, h3, ← value_far_V hd h0 ht]
  simp only [farVal, farRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    farL_eq hd h0 ht, Complex.add_re, Complex.re_ofReal_mul]
  simp only [Comb.val, labelVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **The start row for a large photon mass tends to zero.** First `d → 4`, then `T → ∞`. -/
theorem farRow_small {K : ℝ} (hw : ∀ᶠ d in toFour, |farW.val prob d 1| ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ᶠ d in toFour, |farVal d T| ≤ ε := by
  have h1 := (eventually_farFour (p := fun t d => dist (farC d t) 0 < ε / 2)).1
    (Metric.tendsto_nhds.1 fades_farC (ε / 2) (half_pos hε))
  filter_upwards [h1, eventually_gt_atTop 0, eventually_ge_atTop (|K| / (1056 * ε))] with t h2 ht h3
  filter_upwards [toFour_le_irrFour h2, toFour_le_irrFour eventually_irr_pos, hw] with d h4 h5 h6
  rw [dist_zero_right] at h4
  rw [farVal_eq h5.1 h5.2 ht, farW_still h5.1 h5.2 ht one_pos]
  rw [div_le_iff₀ (by positivity)] at h3
  have h7 : |1 / (2112 * t) * farW.val prob d 1| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (by positivity), one_div, ← div_eq_inv_mul,
      div_le_iff₀ (by positivity)]
    linarith [h6.trans (le_abs_self K)]
  linarith [abs_add_le (farC d t).re (1 / (2112 * t) * farW.val prob d 1),
    Complex.abs_re_le_norm (farC d t)]

/-- The bound of `w` from the orders of the poles of the masters that are no single labels. -/
theorem farW_bounded {M : List (Comb × ℕ)} (h : MixedPoles prob M) (hw : (farW, 0) ∈ M) :
    ∃ K, ∀ᶠ d in toFour, |farW.val prob d 1| ≤ K := by
  obtain ⟨K, hK⟩ := h _ hw 1 one_pos (by simp)
  refine ⟨K, hK.curry.mono fun d hd => ?_⟩
  simpa using hd.self_of_nhds

/-- **`FarLimit`** for a reduction whose row `far` has the coefficients of `farRow`. -/
theorem farLimit_of_row {Q : Reduction} {M : List (Comb × ℕ)} (h : MixedPoles prob M)
    (hw : (farW, 0) ∈ M) (e : ∀ᶠ T in atTop, ∀ᶠ d in toFour,
      ∑ a, (∑ i, Q.far i * Q.C d T i a) * Q.mast prob d T a = farVal d T) : Q.FarLimit prob := by
  obtain ⟨K, hK⟩ := farW_bounded h hw
  intro ε hε
  filter_upwards [farRow_small hK hε, e] with T h1 h2
  filter_upwards [h1, h2] with d h3 h4
  rwa [h4]

end QED.FourLoop.SetThree.Num

end
