/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3LogSqPrimitive

/-!
# Products of affine logarithms over one pole

Polarization reduces a product of two logarithms to squares, the third of
which is the logarithm of a quotient. Its fractional-linear substitution
has at most two poles.
-/

public section

open Real Filter Topology

namespace QED.ThreeLoopE

private theorem i3e_sign_eventually {g : ℝ → ℝ} {f : ℝ} (hg : ContinuousAt g f)
    (hf : g f ≠ 0) :
    ∀ᶠ y in 𝓝 f, (if 0 < g y then (1 : ℝ) else -1) = if 0 < g f then 1 else -1 := by
  rcases lt_or_gt_of_ne hf with h | h
  · filter_upwards [hg.eventually (gt_mem_nhds h)] with y hy
    simp only [ite_eq_right (not_lt_of_ge hy.le), ite_eq_right (not_lt_of_ge h.le)]
  · filter_upwards [hg.eventually (lt_mem_nhds h)] with y hy
    simp only [ite_eq_left hy, ite_eq_left h]

private theorem i3e_sign_mul_pos {g : ℝ} (hg : g ≠ 0) :
    0 < (if 0 < g then (1 : ℝ) else -1) * g := by
  rcases lt_or_gt_of_ne hg with h | h
  · simpa only [ite_eq_right (not_lt_of_ge h.le), neg_one_mul] using neg_pos.mpr h
  · simpa only [ite_eq_left h, one_mul] using h

private theorem i3e_sign_ne (g : ℝ) : (if 0 < g then (1 : ℝ) else -1) ≠ 0 := by
  split <;> norm_num

private theorem i3e_log_sign_mul (g : ℝ) :
    log ((if 0 < g then (1 : ℝ) else -1) * g) = log g := by
  split <;> simp only [one_mul, neg_one_mul, log_neg_eq_log]

private theorem hasDerivAt_i3eAffineOfPrimitive {P : ℝ → ℝ → ℝ} {n : ℕ} {a r f : ℝ}
    (hP : ∀ {k u : ℝ}, 0 < u → u ≠ k → HasDerivAt (P k) (log u ^ n / (u - k)) u)
    (ha : f + a ≠ 0) (hr : f + r ≠ 0) :
    HasDerivAt (fun y =>
      let σ := if 0 < y + a then (1 : ℝ) else -1
      P (σ * (a - r)) (σ * (y + a))) (log (f + a) ^ n / (f + r)) f := by
  let σ : ℝ := if 0 < f + a then 1 else -1
  let u := fun y => σ * (y + a)
  have hσ : σ ≠ 0 := i3e_sign_ne _
  have hu : 0 < u f := i3e_sign_mul_pos ha
  have he : u f - σ * (a - r) = σ * (f + r) := by unfold u; ring
  have hne := sub_ne_zero.mp (he.symm ▸ mul_ne_zero hσ hr)
  have huD : HasDerivAt u σ f := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id f).add_const a).const_mul σ
  have h := (hP hu hne).comp f huD
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · have hcont : Continuous (fun y : ℝ => y + a) := by fun_prop
    filter_upwards [i3e_sign_eventually hcont.continuousAt ha] with y hy
    simp only [hy, u, σ, Function.comp_apply]
  · rw [he, show log (u f) = log (f + a) from i3e_log_sign_mul _]
    field_simp [hσ, hr]

/-- Primitive of the log of one affine factor over a simple pole. -/
@[expose] noncomputable def i3eAffineLogPrim (a r f : ℝ) : ℝ :=
  let σ := if 0 < f + a then (1 : ℝ) else -1
  i3eLogPolePrim (σ * (a - r)) (σ * (f + a))

/-- Primitive of the log square of one affine factor over a simple pole. -/
@[expose] noncomputable def i3eAffineLogSqPrim (a r f : ℝ) : ℝ :=
  let σ := if 0 < f + a then (1 : ℝ) else -1
  i3eLogSqPolePrim (σ * (a - r)) (σ * (f + a))

/-- The derivative of the first-power affine logarithm primitive. -/
theorem hasDerivAt_i3eAffineLogPrim {a r f : ℝ} (ha : f + a ≠ 0) (hr : f + r ≠ 0) :
    HasDerivAt (i3eAffineLogPrim a r) (log (f + a) / (f + r)) f := by
  exact (hasDerivAt_i3eAffineOfPrimitive (n := 1)
    (fun hu hne => (hasDerivAt_i3eLogPolePrim hu hne).congr_deriv (by rw [pow_one])) ha hr
    ).congr_deriv (by rw [pow_one])

/-- The derivative of the square of a single affine logarithm. -/
theorem hasDerivAt_i3eAffineLogSqPrim {a r f : ℝ} (ha : f + a ≠ 0) (hr : f + r ≠ 0) :
    HasDerivAt (i3eAffineLogSqPrim a r) (log (f + a) ^ 2 / (f + r)) f :=
  hasDerivAt_i3eAffineOfPrimitive hasDerivAt_i3eLogSqPolePrim ha hr

/-- Primitive of the squared log of the ratio of two affine factors. -/
@[expose] noncomputable def i3eLogRatioSqPrim (a b r f : ℝ) : ℝ :=
  let z := (f + a) / (f + b)
  let σ := if 0 < z then (1 : ℝ) else -1
  let u := σ * z
  if a = b then 0
  else if b = r then -i3eLogSqPolePrim σ u
  else i3eLogSqPolePrim (σ * (a - r) / (b - r)) u - i3eLogSqPolePrim σ u

/-- The fractional-linear substitution gives the squared log-ratio derivative. -/
theorem hasDerivAt_i3eLogRatioSqPrim {a b r f : ℝ} (ha : f + a ≠ 0)
    (hb : f + b ≠ 0) (hr : f + r ≠ 0) :
    HasDerivAt (i3eLogRatioSqPrim a b r)
      ((log (f + a) - log (f + b)) ^ 2 / (f + r)) f := by
  by_cases hab : a = b
  · subst b
    unfold i3eLogRatioSqPrim
    simp only [ite_true, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
    exact hasDerivAt_const _ _
  let z := fun y => (y + a) / (y + b)
  let σ : ℝ := if 0 < z f then 1 else -1
  let u := fun y => σ * z y
  let D := σ * ((b - a) / (f + b) ^ 2)
  have hZ : HasDerivAt z ((b - a) / (f + b) ^ 2) f := by
    refine (((hasDerivAt_id f).add_const a).div ((hasDerivAt_id f).add_const b) hb).congr_deriv ?_
    simp only [id_eq, one_mul, mul_one]
    congr 1
    ring
  have hz : z f ≠ 0 := div_ne_zero ha hb
  have hσ : σ ≠ 0 := i3e_sign_ne _
  have hu : 0 < u f := i3e_sign_mul_pos hz
  have huD : HasDerivAt u D f := hZ.const_mul σ
  have hL : log (u f) = log (f + a) - log (f + b) := by
    rw [show log (u f) = log (z f) from i3e_log_sign_mul _, show z f = _ from rfl, log_div ha hb]
  have hS : u f - σ = σ * (a - b) / (f + b) := by
    dsimp only [u, z]
    field_simp [hb]
    ring
  have hba := sub_ne_zero.mpr hab
  have hne := sub_ne_zero.mp (hS.symm ▸ div_ne_zero (mul_ne_zero hσ hba) hb)
  have hSrate : D / (u f - σ) = -(f + b)⁻¹ := by
    rw [hS]
    dsimp only [D]
    field_simp [hσ, hb, hba]
    ring
  have hB := (hasDerivAt_i3eLogSqPolePrim hu hne).comp f huD
  by_cases hbr : b = r
  · refine (hB.neg.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [i3e_sign_eventually hZ.continuousAt hz] with y hy
      have hy' : (if 0 < (y + a) / (y + b) then (1 : ℝ) else -1) = σ := hy
      simp only [i3eLogRatioSqPrim, ite_eq_right hab, ite_eq_left hbr, hy', u, z,
        Pi.neg_apply, Function.comp_apply]
    · rw [← hbr, ← hL]
      calc
        _ = -(log (u f) ^ 2 * (D / (u f - σ))) := by ring
        _ = _ := by rw [hSrate]; ring
  · let k := σ * (a - r) / (b - r)
    have hbr₀ := sub_ne_zero.mpr hbr
    have hK : u f - k = σ * (b - a) * (f + r) / ((f + b) * (b - r)) := by
      dsimp only [u, z, k]
      field_simp [hb, hbr₀]
      ring
    have hkab := sub_ne_zero.mpr (Ne.symm hab)
    have hkne := sub_ne_zero.mp (hK.symm ▸
      div_ne_zero (mul_ne_zero (mul_ne_zero hσ hkab) hr) (mul_ne_zero hb hbr₀))
    have hKrate : D / (u f - k) = (f + r)⁻¹ - (f + b)⁻¹ := by
      rw [hK]
      dsimp only [D]
      field_simp [hσ, hkab, hb, hr, hbr₀]
      ring
    have hA := (hasDerivAt_i3eLogSqPolePrim hu hkne).comp f huD
    refine ((hA.sub hB).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [i3e_sign_eventually hZ.continuousAt hz] with y hy
      have hy' : (if 0 < (y + a) / (y + b) then (1 : ℝ) else -1) = σ := hy
      simp only [i3eLogRatioSqPrim, ite_eq_right hab, ite_eq_right hbr, hy', u, z, k,
        Pi.sub_apply, Function.comp_apply]
    · rw [← hL]
      calc
        _ = log (u f) ^ 2 * (D / (u f - k) - D / (u f - σ)) := by ring
        _ = _ := by rw [hKrate, hSrate]; ring

/-- Primitive of the product of two affine logarithms over one pole. -/
@[expose] noncomputable def i3eAffineLogProductPrim (a b r f : ℝ) : ℝ :=
  (i3eAffineLogSqPrim a r f + i3eAffineLogSqPrim b r f - i3eLogRatioSqPrim a b r f) / 2

/-- The logarithm-product primitive by polarization. -/
theorem hasDerivAt_i3eAffineLogProductPrim {a b r f : ℝ} (ha : f + a ≠ 0)
    (hb : f + b ≠ 0) (hr : f + r ≠ 0) :
    HasDerivAt (i3eAffineLogProductPrim a b r) (log (f + a) * log (f + b) / (f + r)) f := by
  refine ((((hasDerivAt_i3eAffineLogSqPrim ha hr).add (hasDerivAt_i3eAffineLogSqPrim hb hr)).sub
    (hasDerivAt_i3eLogRatioSqPrim ha hb hr)).div_const 2).congr_deriv ?_
  ring

end QED.ThreeLoopE
