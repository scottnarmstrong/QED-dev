/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3ElectronEnds

/-!
# Electron moment differentials in affine letters

The intercept contribution and the branch-independent dilogarithm
differential combine into an endpoint log times its rational rate.
-/

public section

open Real Set QED.ThreeLoopD QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The log of the ratio of the two affine endpoints. -/
@[expose] noncomputable def i3eElectronLogRatio (c e f : ℝ) (i : I3eElectronFactor) : ℝ :=
  log (1 + i3eElectronSlope c e f i)

/-- The normalized endpoint difference for an ordinary row of the moment table. -/
@[expose] noncomputable def i3eElectronMoment (c e f : ℝ) (i j : I3eElectronFactor) : ℝ :=
  i3eNormalizedMoment (i3eElectronIntercept c e f i)
    (i3eElectronSlope c e f j) (i3eElectronSlope c e f i)

/-- The endpoint difference with log r in the numerator. -/
@[expose] noncomputable def i3eElectronMomentR (c e f : ℝ) (j : I3eElectronFactor) : ℝ :=
  dilogI (-i3eElectronSlope c e f j)

/-- Off-diagonal differential in terms of the logarithmic gap rate. -/
@[expose] noncomputable def i3eElectronMomentRate (x e f : ℝ) (i j : I3eElectronFactor)
    (g : ℝ) : ℝ :=
  let c := x * (1 - x)
  let v := (f + c * e / (c + e))⁻¹
  i3eElectronLogRatio c e f j * (v + g - i3eElectronSlopeRate c e f j) +
    i3eElectronLogRatio c e f i * (i3eElectronSlopeRate c e f i - g) +
    log (i3eElectronEnd c e f i) * (i3eElectronEndRate x e f j - v)

private theorem hasDerivAt_i3eElectronLogRatio {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) (k : I3eElectronFactor) :
    let c := x * (1 - x)
    HasDerivAt (fun y => i3eElectronLogRatio c e y k)
      (i3eElectronEndRate x e f k - (f + c * e / (c + e))⁻¹) f := by
  intro c
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  exact (((hasDerivAt_i3eElectronSlope hc he hf hne k).const_add 1).log
    (i3eElectron_one_add_slope_pos hc he hf k).ne').congr_deriv
    (i3eElectron_one_add_slope_rate hx he hf hne k)

private theorem i3eElectron_end_log_eq {c e f : ℝ} (hc : 0 < c) (he : 0 < e) (hf : 0 < f)
    (k : I3eElectronFactor) :
    log (i3eElectronIntercept c e f k) + i3eElectronLogRatio c e f k =
      log (i3eElectronEnd c e f k) := by
  unfold i3eElectronLogRatio
  rw [← log_mul (i3eElectronIntercept_pos hc he hf k).ne'
    (i3eElectron_one_add_slope_pos hc he hf k).ne', i3eElectronEnd_eq hc he hf k]

private theorem hasDerivAt_i3eElectronMoment_of_gap {x e f g : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) (i j : I3eElectronFactor)
    (hsub : i3eElectronSlope (x * (1 - x)) e f i ≠ i3eElectronSlope (x * (1 - x)) e f j)
    (hgap : let c := x * (1 - x)
      let t := i3eElectronSlope c e f i
      let s := i3eElectronSlope c e f j
      (t * i3eElectronSlopeRate c e f i - s * i3eElectronSlopeRate c e f j) / (t - s) = g) :
    HasDerivAt (fun y => i3eElectronMoment (x * (1 - x)) e y i j)
      (i3eElectronMomentRate x e f i j g) f := by
  let c := x * (1 - x)
  let V := (f + c * e / (c + e))⁻¹
  let s := i3eElectronSlope c e f j
  let t := i3eElectronSlope c e f i
  let ds := s * i3eElectronSlopeRate c e f j
  let dt := t * i3eElectronSlopeRate c e f i
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hs₀ : s ≠ 0 := i3eElectronSlope_ne_zero hc he hf hne j
  have ht₀ : t ≠ 0 := i3eElectronSlope_ne_zero hc he hf hne i
  have hs := hasDerivAt_i3eElectronSlope hc he hf hne j
  have ht := hasDerivAt_i3eElectronSlope hc he hf hne i
  have hC := hasDerivAt_i3eNormalizedEndpoint hs ht hs₀ ht₀ hsub
    (i3eElectron_one_add_slope_pos hc he hf i) (i3eElectron_one_add_slope_pos hc he hf j)
  have hD := ((hasDerivAt_i3eElectronIntercept_log hc he hf i).mul
    (hasDerivAt_i3eElectronLogRatio hx he hf hne j)).add hC
  refine hD.congr_deriv ?_
  have hds : ds / s = i3eElectronSlopeRate c e f j := mul_div_cancel_left₀ _ hs₀
  have hdt : dt / t = i3eElectronSlopeRate c e f i := mul_div_cancel_left₀ _ ht₀
  have hsE : ds / (1 + s) = i3eElectronEndRate x e f j - V :=
    i3eElectron_one_add_slope_rate hx he hf hne j
  have hG : (dt - ds) / (t - s) = g := hgap
  change V * log (1 + s) + log (i3eElectronIntercept c e f i) *
      (i3eElectronEndRate x e f j - V) +
    (log (1 + t) * (ds / (1 + s) + dt / t - (dt - ds) / (t - s)) +
      log (1 + s) * ((dt - ds) / (t - s) - ds / s)) = _
  rw [hsE, hds, hdt, hG]
  unfold i3eElectronMomentRate
  dsimp only
  rw [← i3eElectron_end_log_eq hc he hf i]
  change _ = log (1 + s) * (V + g - i3eElectronSlopeRate c e f j) +
    log (1 + t) * (i3eElectronSlopeRate c e f i - g) +
    (log (i3eElectronIntercept c e f i) + log (1 + t)) * (i3eElectronEndRate x e f j - V)
  ring

/-- Both orders of each active off-diagonal pair have the same gap rate. -/
theorem hasDerivAt_i3eElectronMoment_pair {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) (k : I3eElectronPair) :
    let c := x * (1 - x)
    let i := k.factors.1
    let j := k.factors.2
    let g := i3eElectronPairRate c e f k
    HasDerivAt (fun y => i3eElectronMoment c e y i j)
      (i3eElectronMomentRate x e f i j g) f ∧
    HasDerivAt (fun y => i3eElectronMoment c e y j i)
      (i3eElectronMomentRate x e f j i g) f := by
  intro c i j g
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hsub := sub_ne_zero.mp (i3eElectronSlope_sub_ne_zero hc he hf hne k)
  have hG := i3eElectronSlope_sub_rate hc he hf hne k
  refine ⟨hasDerivAt_i3eElectronMoment_of_gap hx he hf hne i j hsub hG, ?_⟩
  refine hasDerivAt_i3eElectronMoment_of_gap hx he hf hne j i hsub.symm ?_
  dsimp only at hG ⊢
  change _ = i3eElectronPairRate c e f k
  conv_rhs => rw [← hG, ← neg_div_neg_eq _ _]
  simp only [neg_sub]
  rfl

/-- Diagonal derivative in endpoint logarithms. -/
theorem hasDerivAt_i3eElectronMoment_diagonal {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) (i : I3eElectronFactor) :
    let c := x * (1 - x)
    let v := (f + c * e / (c + e))⁻¹
    HasDerivAt (fun y => i3eElectronMoment c e y i i)
      (i3eElectronLogRatio c e f i * v +
        log (i3eElectronEnd c e f i) * (i3eElectronEndRate x e f i - v)) f := by
  intro c v
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  let L := fun y => i3eElectronLogRatio c e y i
  have hL : HasDerivAt L (i3eElectronEndRate x e f i - v) f :=
    hasDerivAt_i3eElectronLogRatio hx he hf hne i
  have h := ((hasDerivAt_i3eElectronIntercept_log hc he hf i).mul hL).add
    ((hL.pow 2).div_const 2)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · have hs := hasDerivAt_i3eElectronSlope hc he hf hne i
    filter_upwards [hs.continuousAt.eventually_ne (i3eElectronSlope_ne_zero hc he hf hne i)]
      with y hy
    simp only [i3eElectronMoment, i3eNormalizedMoment, i3eNormalizedEndpoint_same hy, L,
      i3eElectronLogRatio, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  · simp only [Nat.reduceSub, pow_one]
    rw [← i3eElectron_end_log_eq hc he hf i]
    change _ = L f * v + (log (i3eElectronIntercept c e f i) + L f) *
      (i3eElectronEndRate x e f i - v)
    ring

/-- Derivative of the log-r row. -/
theorem hasDerivAt_i3eElectronMomentR {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hne : c ≠ e * f) (j : I3eElectronFactor) :
    HasDerivAt (fun y => i3eElectronMomentR c e y j)
      (-i3eElectronLogRatio c e f j * i3eElectronSlopeRate c e f j) f := by
  have hs₀ := i3eElectronSlope_ne_zero hc he hf hne j
  have h := hasDerivAt_i3eNormalizedMoment_log_r (hasDerivAt_i3eElectronSlope hc he hf hne j)
    hs₀ (i3eElectron_one_add_slope_pos hc he hf j)
  exact h.congr_deriv (by rw [mul_div_cancel_left₀ _ hs₀]; rfl)

/-- The subtracted second endpoint is the affine slope. -/
theorem i3eElectron_end_sub_intercept {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (i : I3eElectronFactor) :
    i3eElectronEnd c e f i - i3eElectronIntercept c e f i =
      i3eElectronIntercept c e f i * i3eElectronSlope c e f i := by
  rw [← i3eElectronEnd_eq hc he hf i]
  ring

/-- The normalized ordinary-row moment is the original endpoint quotient times its slope. -/
theorem i3eElectronMoment_eq_quotient {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hne : c ≠ e * f) (i j : I3eElectronFactor) :
    let a := i3eElectronIntercept c e f i
    let b := i3eElectronEnd c e f i - a
    let c₀ := i3eElectronIntercept c e f j
    let d := i3eElectronEnd c e f j - c₀
    d * i3ePhotonQuotient a b c₀ d = i3eElectronMoment c e f i j := by
  intro a b c₀ d
  have ha := i3eElectronIntercept_pos hc he hf i
  have hc₀ := i3eElectronIntercept_pos hc he hf j
  have hb : b = a * i3eElectronSlope c e f i := i3eElectron_end_sub_intercept hc he hf i
  have hd : d = c₀ * i3eElectronSlope c e f j := i3eElectron_end_sub_intercept hc he hf j
  have hd₀ : d ≠ 0 := hd.symm ▸ mul_ne_zero hc₀.ne' (i3eElectronSlope_ne_zero hc he hf hne j)
  have heq : c₀ + d = i3eElectronEnd c e f j := by dsimp [d]; ring
  have hpos := heq ▸ i3eElectronEnd_pos hc he hf j
  rw [i3ePhotonQuotient_mul_slope ha hc₀ hd₀ hpos, hb, hd,
    mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hc₀.ne']
  rfl

/-- The normalized log-r row is the original endpoint quotient times its slope. -/
theorem i3eElectronMomentR_eq_quotient {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hne : c ≠ e * f) (j : I3eElectronFactor) :
    let c₀ := i3eElectronIntercept c e f j
    let d := i3eElectronEnd c e f j - c₀
    d * i3ePhotonQuotient 0 1 c₀ d = i3eElectronMomentR c e f j := by
  intro c₀ d
  have hc₀ := i3eElectronIntercept_pos hc he hf j
  have hd : d = c₀ * i3eElectronSlope c e f j := i3eElectron_end_sub_intercept hc he hf j
  have hd₀ : d ≠ 0 := hd.symm ▸ mul_ne_zero hc₀.ne' (i3eElectronSlope_ne_zero hc he hf hne j)
  rw [i3ePhotonQuotient_mul_slope_log_r hd₀, neg_div, hd, mul_div_cancel_left₀ _ hc₀.ne']
  rfl

end QED.ThreeLoopE
