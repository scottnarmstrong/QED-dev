/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.ExtraIntegrals
public import QED.ThreeLoopE.SetEMastersI3Photon
public import QED.ThreeLoopD.SetDMastersI3FValPhoton

/-!
# The first photon integral of the logarithmic I₃ density

For two positive linear functions U and F, the quotient y = U/F
reduces the logarithmic density to a dilogarithm primitive.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- Primitive in the quotient y = U/F, where k is the linear determinant. -/
@[expose] noncomputable def i3ePhotonPrimitive (a c k y : ℝ) : ℝ :=
  ((log k - log a) * log y + 2 * log y ^ 2 + Li₂ (c * y / a)) / k

private theorem i3e_photon_linear_deriv {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hk : 0 < a * d - c * b) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x => i3ePhotonPrimitive a c (a * d - c * b) ((a * x + b) / (c * x + d)))
      ((4 * log (a * x + b) - 3 * log (c * x + d)) / ((a * x + b) * (c * x + d))) x := by
  let U := a * x + b
  let F := c * x + d
  let k := a * d - c * b
  let y := U / F
  have hk0 : 0 < k := hk
  have hU : 0 < U := add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx) hb
  have hF : 0 < F := add_pos_of_nonneg_of_pos (mul_nonneg hc.le hx) hd
  have hy : 0 < y := div_pos hU hF
  have hratio : 1 - c * y / a = k / (a * F) := by
    dsimp [y, k, U, F]
    field_simp [ha.ne', hF.ne']
    ring
  have hz : c * y / a ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (mul_pos hc hy) ha, sub_pos.mp (hratio ▸ div_pos hk (mul_pos ha hF))⟩
  have hderivU := ((hasDerivAt_id x).const_mul a).add_const b
  have hderivF := ((hasDerivAt_id x).const_mul c).add_const d
  have hderivY : HasDerivAt (fun x => (a * x + b) / (c * x + d)) (k / F ^ 2) x := by
    have H := hderivU.div hderivF hF.ne'
    convert H using 1
    · rfl
    · simp only [id_eq, mul_one]
      dsimp [F, k]
      congr 1
      ring
  have hlog := hderivY.log hy.ne'
  have hpoly := (hasDerivAt_Li₂' hz).comp x (hderivY.const_mul c |>.div_const a)
  have hsum := ((hlog.const_mul (log k - log a)).add ((hlog.pow 2).const_mul 2)).add hpoly
  convert hsum.div_const k using 1
  · rfl
  change _ = ((log k - log a) * (k / F ^ 2 / y) +
    2 * (2 * log y ^ (2 - 1 : ℕ) * (k / F ^ 2 / y)) +
    (-log (1 - c * y / a) / (c * y / a) * (c * (k / F ^ 2) / a))) / k
  rw [hratio, log_div hk0.ne' (mul_pos ha hF).ne', log_mul ha.ne' hF.ne',
    show log y = log U - log F from log_div hU.ne' hF.ne']
  dsimp only [y]
  norm_num only [Nat.reduceSub, pow_one]
  change (4 * log U - 3 * log F) / (U * F) = _
  field_simp [ha.ne', hc.ne', hU.ne', hF.ne', hk0.ne']
  ring

/-- The first photon integration, for arbitrary positive coefficients and determinant. -/
theorem integral_i3e_photon_linear {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hk : 0 < a * d - c * b) :
    ∫ x in Ioi (0 : ℝ), (4 * log (a * x + b) - 3 * log (c * x + d)) /
      ((a * x + b) * (c * x + d)) =
    i3ePhotonPrimitive a c (a * d - c * b) (a / c) -
      i3ePhotonPrimitive a c (a * d - c * b) (b / d) := by
  let U := fun x => a * x + b
  let F := fun x => c * x + d
  let f := fun x => (4 * log (U x) - 3 * log (F x)) / (U x * F x)
  let G := fun x => i3ePhotonPrimitive a c (a * d - c * b) (U x / F x)
  have hU (x : ℝ) (hx : 0 ≤ x) : 0 < U x := add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx) hb
  have hF (x : ℝ) (hx : 0 ≤ x) : 0 < F x := add_pos_of_nonneg_of_pos (mul_nonneg hc.le hx) hd
  have hUD : Tendsto U atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)
  have hY : Tendsto (fun x => U x / F x) atTop (𝓝 (a / c)) := i3V_tendsto_ratio hc
  have hlogY : Tendsto (fun x => log (U x / F x)) atTop (𝓝 (log (a / c))) :=
    (continuousAt_log (div_pos ha hc).ne').tendsto.comp hY
  have hy : ∀ᶠ x in atTop, c * (U x / F x) / a ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hpos := div_pos (mul_pos hc (div_pos (hU x hx) (hF x hx))) ha
    refine ⟨by linarith, (div_le_iff₀ ha).mpr ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (hF x hx)]
    dsimp only [U, F]
    nlinarith
  have hnorm : Tendsto (fun x => c * (U x / F x) / a) atTop (𝓝 (1 : ℝ)) := by
    have h₀ := (hY.const_mul c).div_const a
    convert h₀ using 1
    field_simp [hc.ne', ha.ne']
  have hPoly : Tendsto (fun x => Li₂ (c * (U x / F x) / a)) atTop (𝓝 (Li₂ 1)) :=
    (continuousOn_Li₂ 1 (by norm_num)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hnorm, hy⟩)
  have hlim : Tendsto G atTop (𝓝 (i3ePhotonPrimitive a c (a * d - c * b) (a / c))) := by
    unfold G i3ePhotonPrimitive
    rw [show c * (a / c) / a = 1 by field_simp [hc.ne', ha.ne']]
    exact (((hlogY.const_mul _).add ((hlogY.pow 2).const_mul 2)).add hPoly).div_const _
  have hD (x : ℝ) (hx : 0 ≤ x) : HasDerivAt G (f x) x :=
    i3e_photon_linear_deriv ha hb hc hd hk hx
  have hUlog := tendsto_log_atTop.comp hUD
  have hpos : ∀ᶠ x in atTop, 0 ≤ f x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      (tendsto_atTop.1 hUlog) (3 * |log (a / c)| + 3),
      (hlogY.eventually (lt_mem_nhds (show log (a / c) - 1 < log (a / c) by linarith)))] with
      x hx hl hy
    change 0 ≤ (4 * log (U x) - 3 * log (F x)) / (U x * F x)
    refine div_nonneg ?_ (mul_pos (hU x hx) (hF x hx)).le
    rw [log_div (hU x hx).ne' (hF x hx).ne'] at hy
    change _ ≤ log (U x) at hl
    linarith [neg_abs_le (log (a / c))]
  obtain ⟨B, hB⟩ := eventually_atTop.1 hpos
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hiTail : IntegrableOn f (Ioi B₀) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x hx => hD x (hB₀.trans hx))
      (fun x hx => hB x ((le_max_left B 0).trans hx.le)) hlim
  have hcont : ContinuousOn f (Icc 0 B₀) := by
    have hUc : Continuous U := by unfold U; fun_prop
    have hFc : Continuous F := by unfold F; fun_prop
    exact (((hUc.continuousOn.log (fun x hx => (hU x hx.1).ne')).const_mul 4).sub
      ((hFc.continuousOn.log (fun x hx => (hF x hx.1).ne')).const_mul 3)).div
      (hUc.continuousOn.mul hFc.continuousOn) (fun x hx => (mul_pos (hU x hx.1) (hF x hx.1)).ne')
  have hi : IntegrableOn f (Ioi 0) :=
    (hcont.integrableOn_Icc.union hiTail).mono_set fun x hx =>
      if h : x ≤ B₀ then Or.inl ⟨hx.le, h⟩ else Or.inr (lt_of_not_ge h)
  simpa only [G, U, F, mul_zero, zero_add] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => hD x hx) hi hlim

/-- First photon integral in the parameters used by the remaining three integrations. -/
theorem integral_i3e_photon_d1 {c e1 d3 e3 : ℝ} (hc : 0 < c) (he1 : 0 < e1) (hd3 : 0 < d3)
    (he3 : 0 < e3) :
    let a := d3 + c + e3
    let b := (c + e1) * d3 + i3VDel c e1 e3
    let a' := a + e3 ^ 2
    let b' := (c + e1 + e1 ^ 2) * d3 + (1 + e1 + e3) * i3VDel c e1 e3
    let k := (e1 * d3 + i3VDel c e1 e3) ^ 2
    ∫ d1 in Ioi (0 : ℝ), i3ePhotonWeight c d1 e1 d3 e3 =
      i3ePhotonPrimitive a a' k (a / a') - i3ePhotonPrimitive a a' k (b / b') := by
  intro a b a' b' k
  have hδ : 0 < i3VDel c e1 e3 := by unfold i3VDel; positivity
  have he : a * b' - a' * b = k := by
    dsimp [a, b, a', b', k, i3VDel]
    ring
  have hk : 0 < k := by unfold k; positivity
  have hdet : 0 < a * b' - a' * b := he ▸ hk
  have h := integral_i3e_photon_linear (a := a) (b := b) (c := a') (d := b')
    (by unfold a; positivity) (by unfold b; positivity)
    (by unfold a' a; positivity) (by unfold b'; positivity) hdet
  rw [← he, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun d1 _ => ?_
  have hU : i3VU c d1 e1 d3 e3 = a * d1 + b := by
    dsimp [i3VU, a, b, i3VDel]
    ring
  have hF : i3VF c d1 e1 d3 e3 = a' * d1 + b' := by
    dsimp only [i3VF]
    rw [hU]
    dsimp [a, b, a', b', i3VDel]
    ring
  unfold i3ePhotonWeight i3VDens
  rw [hU, hF, one_div, mul_comm, div_eq_mul_inv]

end QED.ThreeLoopE
