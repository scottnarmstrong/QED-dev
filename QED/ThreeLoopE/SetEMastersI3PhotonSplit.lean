/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3PhotonClosed

/-!
# Separation of the constant-order I₃ density

The unweighted logarithmic moments in the two-photon formula combine into
twice the order-zero density. The remaining electron integral therefore
accounts for the terms of weight five.
-/

public section

open Real QED.ThreeLoopD QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The logarithm-over-affine endpoint quotient. -/
@[expose] noncomputable def i3ePhotonQuotient (a b c d : ℝ) : ℝ :=
  if a = 0 then
    (log b * (log (c + d) - log c) + dilogI (-d / c)) / d
  else
    (i3eLogAffinePrimitive (b / d) (a - (b / d) * c) (c + d) -
      i3eLogAffinePrimitive (b / d) (a - (b / d) * c) c) / d

private theorem i3eMixedValue_eq_sub {a b c d : ℝ} (hd : d ≠ 0) :
    i3eWeightedLogMoment a b c d = i3eLogMoment a b - c * i3ePhotonQuotient a b c d := by
  simp only [i3eWeightedLogMoment, i3ePhotonQuotient, ite_eq_right hd]

private theorem i3VLI_eq_log_moment {α β γ δ : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hg : 0 < γ) (hd : 0 < δ) (hne : α * δ - β * γ ≠ 0) :
    i3VLI α β γ δ =
      (i3eLogMoment (α * (δ / γ)) (β - α * (δ / γ)) + 1) / (γ * δ) := by
  let a := α * (δ / γ)
  let b := β - a
  have ha0 : 0 < a := mul_pos ha (div_pos hd hg)
  have he : α * δ - β * γ = -b * γ := by
    unfold b a
    field_simp [hg.ne']
    ring
  have hb0 : b ≠ 0 := by
    intro h
    apply hne
    rw [he, h, neg_zero, zero_mul]
  have hsum : a + b = β := by unfold b; ring
  have harg : α * δ / (β * γ) = a / β := by
    dsimp only [a]
    field_simp [hb.ne', hg.ne']
  unfold i3VLI
  change _ = (i3eLogMoment a b + 1) / (γ * δ)
  rw [harg, log_div ha0.ne' hb.ne', i3eLogMoment, ite_eq_right hb0, hsum, he]
  have hprod : α * δ = a * γ := by unfold a; field_simp [hg.ne']
  have hβ : β = a + b := hsum.symm
  field_simp [hg.ne', hd.ne', hb0]
  rw [mul_comm δ α, hprod, ← hsum]
  ring

/-- Two-photon density after subtracting twice the constant-order density. -/
@[expose] noncomputable def i3ePhotonLogPeriod (c e1 e3 : ℝ) : ℝ :=
  let δ := i3VDel c e1 e3
  let j := δ / e1
  let A := (j, c + e3 - j)
  let B := ((c + e1) * j, δ - (c + e1) * j)
  let C := (j, c + e3 - j + e3 ^ 2)
  let D := ((c + e1 + e1 ^ 2) * j, (1 + e1 + e3) * δ - (c + e1 + e1 ^ 2) * j)
  let R : ℝ × ℝ := (0, 1)
  let M := fun (P Q : ℝ × ℝ) => Q.1 * i3ePhotonQuotient P.1 P.2 Q.1 Q.2
  (i3eCompactPhoton c e1 e3 1 + (3 * M A A + M B A + (-3) * M C A + (-1) * M R A
    + (-4) * M B B + 3 * M D B + M R B + (-4) * M A C
    + 4 * M C C + (-1) * M D C + M R C + 4 * M B D
    + (-3) * M D D + (-1) * M R D)) / (δ * e1)

/-- The coefficient of the weight-four density is exactly two. -/
theorem i3eAfterPhotons_eq_two_i3VF2_add {c e1 e3 : ℝ} (hc : 0 < c) (he1 : 0 < e1)
    (he3 : 0 < e3) (hne : c ≠ e1 * e3) :
    i3eAfterPhotons c e1 e3 = 2 * i3VF2 c e1 e3 + i3ePhotonLogPeriod c e1 e3 := by
  set δ := i3VDel c e1 e3 with hδdef
  set j := δ / e1 with hjdef
  have hδ : 0 < δ := by rw [hδdef, i3VDel]; positivity
  have hA : 1 * δ - (c + e3) * e1 = c * e3 := by rw [hδdef, i3VDel]; ring
  have hB : (c + e1) * δ - δ * e1 = c * δ := by ring
  have hC : 1 * δ - (c + e3 + e3 ^ 2) * e1 = e3 * (c - e1 * e3) := by
    rw [hδdef, i3VDel]; ring
  have hD : (c + e1 + e1 ^ 2) * δ - ((1 + e1 + e3) * δ) * e1 = δ * (c - e1 * e3) := by
    ring
  have ha : 1 * δ - (c + e3) * e1 ≠ 0 := hA ▸ mul_ne_zero hc.ne' he3.ne'
  have hb : (c + e1) * δ - δ * e1 ≠ 0 := hB ▸ mul_ne_zero hc.ne' hδ.ne'
  have hc' : 1 * δ - (c + e3 + e3 ^ 2) * e1 ≠ 0 :=
    hC ▸ mul_ne_zero he3.ne' (sub_ne_zero.mpr hne)
  have hd : (c + e1 + e1 ^ 2) * δ - ((1 + e1 + e3) * δ) * e1 ≠ 0 :=
    hD ▸ mul_ne_zero hδ.ne' (sub_ne_zero.mpr hne)
  have hn {α β : ℝ} (h : α * δ - β * e1 ≠ 0) : β - α * j ≠ 0 := by
    intro he
    have := sub_eq_zero.mp he
    apply h
    rw [this, hjdef]
    field_simp [he1.ne']
    ring
  have hna : c + e3 - j ≠ 0 := by simpa only [one_mul] using hn ha
  have hnb := hn hb
  have hnc : c + e3 - j + e3 ^ 2 ≠ 0 := by
    convert hn hc' using 1
    simp only [one_mul]
    ring
  have hnd := hn hd
  have hvA := i3VLI_eq_log_moment (α := 1) (β := c + e3) (by norm_num) (by positivity) he1 hδ ha
  have hvB := i3VLI_eq_log_moment (α := c + e1) (β := δ) (by positivity) hδ he1 hδ hb
  have hvC := i3VLI_eq_log_moment (α := 1) (β := c + e3 + e3 ^ 2)
    (by norm_num) (by positivity) he1 hδ hc'
  have hvD := i3VLI_eq_log_moment (α := c + e1 + e1 ^ 2) (β := (1 + e1 + e3) * δ)
    (by positivity) (by positivity) he1 hδ hd
  have hcSlope : c + e3 + e3 ^ 2 - j = c + e3 - j + e3 ^ 2 := by ring
  unfold i3eAfterPhotons i3ePhotonLogPeriod i3VF2
  dsimp only
  simp only [← hδdef, ← hjdef]
  simp only [← hjdef, one_mul, hcSlope] at hvA hvB hvC hvD
  simp only [i3eMixedValue_eq_sub hna, i3eMixedValue_eq_sub hnb, i3eMixedValue_eq_sub hnc,
    i3eMixedValue_eq_sub hnd, hvA, hvB, hvC, hvD]
  rw [mul_comm e1 δ]
  ring

end QED.ThreeLoopE
