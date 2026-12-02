/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12Def
public import QED.ThreeLoopD.SetDMastersI12RHighSParUExact
import QED.ThreeLoopD.SetDMastersI12RHighSRefl

/-!
# Set (d), master `I₁₂`: exact transport of the two `Φ₀` terms in `R₁`

The decomposition of `Φ₁` in `QED/ThreeLoopD/SetDMastersI12Def.lean` puts its
two `Φ₀` contributions into a common one-scale form. Their two rational changes
of variable convert the weighted integrands to a common Mellin factor and the
inner kernels in `QED/ThreeLoopD/SetDMastersI12RHighSParUExact.lean`.
-/

public section

open Set Complex

namespace QED.ThreeLoopD

/-- Exact decomposition of the numerator remainder at positive `X,Y` with `X < 1`. -/
theorem i12HS_Phi1_split (ε : ℂ) {X Y : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hY : 0 < Y) :
    i12Phi1 ε X Y =
      ((1 - X : ℝ) : ℂ) ^ (1 - 3 * ε) * i12Phi0 ε (X / (1 - X)) Y - i12Phi0 ε X Y +
        (Y : ℂ) ^ (1 - 3 * ε) * ((((1 - X : ℝ) : ℂ) ^ (2 - 3 * ε) - 1) / (X : ℂ)) +
        (2 - 3 * ε) * ((X : ℂ) ^ (1 - 3 * ε) + (Y : ℂ) ^ (1 - 3 * ε)) := by
  let p := 1 - X
  have hp : 0 < p := sub_pos.mpr hX.2
  have hpx : 0 < X / p := div_pos hX.1 hp
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hX' : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.1.ne'
  have hY' : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.ne'
  have hxpy : p * (X / p + Y) = X + Y - X * Y := by
    rw [mul_add, show p * (X / p) = X by field_simp [hp.ne']]
    dsimp [p]
    ring
  have hprod {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (a : ℂ) ^ (2 - 3 * ε) * (b : ℂ) ^ (2 - 3 * ε) =
        ((a * b : ℝ) : ℂ) ^ (2 - 3 * ε) := by
    rw [ofReal_mul, mul_cpow_ofReal_nonneg ha hb]
  have hxa : (p : ℂ) ^ (2 - 3 * ε) * ((X / p : ℝ) : ℂ) ^ (2 - 3 * ε) =
      (X : ℂ) ^ (2 - 3 * ε) := by
    rw [hprod hp.le hpx.le, show p * (X / p) = X by field_simp [hp.ne']]
  have hxya :
      (p : ℂ) ^ (2 - 3 * ε) * ((X / p + Y : ℝ) : ℂ) ^ (2 - 3 * ε) =
        ((X + Y - X * Y : ℝ) : ℂ) ^ (2 - 3 * ε) := by
    rw [hprod hp.le (by positivity), hxpy]
  have hp0 : (p : ℂ) ^ (1 - 3 * ε) * (p : ℂ) = (p : ℂ) ^ (2 - 3 * ε) := by
    simpa only [cpow_one, show 1 - 3 * ε + 1 = 2 - 3 * ε by ring] using
      (cpow_add (1 - 3 * ε) 1 hp').symm
  have hY0 : (Y : ℂ) ^ (1 - 3 * ε) * (Y : ℂ) = (Y : ℂ) ^ (2 - 3 * ε) := by
    simpa only [cpow_one, show 1 - 3 * ε + 1 = 2 - 3 * ε by ring] using
      (cpow_add (1 - 3 * ε) 1 hY').symm
  have hpden : ((X / p * Y : ℝ) : ℂ) * (p : ℂ) = ((X * Y : ℝ) : ℂ) := by
    push_cast
    field_simp [hp']
  change _ = (p : ℂ) ^ (1 - 3 * ε) * _ - _ + _ + _
  simp only [i12Phi1, i12Phi0]
  have hA : (p : ℂ) ^ (1 - 3 * ε) *
      (((X / p + Y : ℝ) : ℂ) ^ (2 - 3 * ε) - ((X / p : ℝ) : ℂ) ^ (2 - 3 * ε) -
        (Y : ℂ) ^ (2 - 3 * ε)) / ((X / p * Y : ℝ) : ℂ) =
      (((X + Y - X * Y : ℝ) : ℂ) ^ (2 - 3 * ε) - (X : ℂ) ^ (2 - 3 * ε) -
        (p : ℂ) ^ (2 - 3 * ε) * (Y : ℂ) ^ (2 - 3 * ε)) / ((X * Y : ℝ) : ℂ) := by
    have hn : (p : ℂ) ^ (1 - 3 * ε) *
        (((X / p + Y : ℝ) : ℂ) ^ (2 - 3 * ε) - ((X / p : ℝ) : ℂ) ^ (2 - 3 * ε) -
          (Y : ℂ) ^ (2 - 3 * ε)) * (p : ℂ) =
      ((X + Y - X * Y : ℝ) : ℂ) ^ (2 - 3 * ε) - (X : ℂ) ^ (2 - 3 * ε) -
        (p : ℂ) ^ (2 - 3 * ε) * (Y : ℂ) ^ (2 - 3 * ε) := by
      calc
        _ = ((p : ℂ) ^ (1 - 3 * ε) * (p : ℂ)) *
          (((X / p + Y : ℝ) : ℂ) ^ (2 - 3 * ε) - ((X / p : ℝ) : ℂ) ^ (2 - 3 * ε) -
            (Y : ℂ) ^ (2 - 3 * ε)) := by ring
        _ = _ := by rw [hp0, mul_sub, mul_sub, hxa, hxya]
    rw [← hn, ← hpden]
    push_cast
    field_simp [hp', hX', hY']
  rw [← mul_div_assoc, hA, ← hY0, ofReal_mul]
  field_simp [hX', hY']
  ring

/-- The inverse of the positive term's change of variable in `t`. -/
@[expose] noncomputable def i12HSR1PosT (u z : ℝ) : ℝ :=
  z * (1 - u) / (u * (1 + z * (1 - u)))

/-- The positive term's Jacobian in `z`. -/
@[expose] noncomputable def i12HSR1PosJ (u z : ℝ) : ℝ :=
  (1 - u) / (u * (1 + z * (1 - u)) ^ 2)

/-- The inverse of the negative term's change of variable in `t`. -/
@[expose] noncomputable def i12HSR1NegT (u z : ℝ) : ℝ := z * (1 - u) / u

/-- Shared Mellin factor of the two transported terms. -/
@[expose] noncomputable def i12HSR1Mellin (ε : ℂ) (c z : ℝ) : ℂ :=
  (c : ℂ) ^ (-ε - 1) * (z : ℂ) ^ (2 * ε - 1) * i12Phi0 ε (z / c) 1

private theorem i12HSR1_weight_transport (ε : ℂ) {c z u A : ℝ}
    (hc : 0 < c) (hz : 0 < z) (hu : u ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hB : 0 < u * A - z * (1 - u)) :
    let t := z * (1 - u) / (u * A)
    ((1 - u) / (u * A ^ 2) : ℝ) * i12Wt ε c t u *
        ((A⁻¹ : ℝ) : ℂ) ^ (1 - 3 * ε) * (((1 - u) * c : ℝ) : ℂ) ^ (-3 * ε) =
      (c : ℂ) ^ (-ε - 1) * (z : ℂ) ^ (2 * ε - 1) *
        (A : ℂ) ^ (2 * ε - 2) * ((u * A - z * (1 - u) : ℝ) : ℂ) ^ (-ε) := by
  dsimp only
  let t := z * (1 - u) / (u * A)
  have hu₁ : 0 < 1 - u := sub_pos.mpr hu.2
  have hu₀ := hu.1
  have ht : 0 < t := by dsimp [t]; positivity
  have hJ : 0 < (1 - u) / (u * A ^ 2) := by positivity
  have ht₁ : 1 - t = (u * A - z * (1 - u)) / (u * A) := by
    dsimp [t]
    field_simp [hu₀.ne', hA.ne']
  have ht₂ : 0 < 1 - t := by rw [ht₁]; positivity
  change (((1 - u) / (u * A ^ 2) : ℝ) : ℂ) * i12Wt ε c t u *
    ((A⁻¹ : ℝ) : ℂ) ^ (1 - 3 * ε) * (((1 - u) * c : ℝ) : ℂ) ^ (-3 * ε) = _
  have hJexp : (((1 - u) / (u * A ^ 2) : ℝ) : ℂ) =
      exp (Real.log ((1 - u) / (u * A ^ 2)) : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hJ]
  rw [hJexp, i12Wt, i12_cpow_lin (mul_pos hc ht), i12_cpow_lin ht₂,
    i12_cpow_lin (mul_pos hu₀ hu₁), i12_cpow_lin (inv_pos.mpr hA),
    i12_cpow_lin (mul_pos hu₁ hc), i12_cpow_lin hc, i12_cpow_lin hz, i12_cpow_lin hA,
    i12_cpow_lin hB]
  simp only [← exp_add]
  congr 1
  rw [ht₁]
  dsimp [t]
  have hU : u * A ≠ 0 := mul_ne_zero hu₀.ne' hA.ne'
  have hzU : z * (1 - u) ≠ 0 := mul_ne_zero hz.ne' hu₁.ne'
  rw [Real.log_div hu₁.ne' (mul_ne_zero hu₀.ne' (pow_ne_zero _ hA.ne')),
    Real.log_mul hc.ne' (div_ne_zero hzU hU), Real.log_div hzU hU,
    Real.log_div hB.ne' hU, Real.log_mul hz.ne' hu₁.ne', Real.log_inv,
    Real.log_mul hu₁.ne' hc.ne', Real.log_mul hu₀.ne' hu₁.ne',
    Real.log_mul hu₀.ne' (pow_ne_zero _ hA.ne'), Real.log_pow,
    Real.log_mul hu₀.ne' hA.ne']
  push_cast
  ring

/-- Exact pointwise transport of the positive `Φ₀` contribution of `R₁`. -/
theorem i12HSR1Pos_transport (ε : ℂ) {c z u : ℝ} (hc : 0 < c) (hz : 0 < z)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hb : 0 < u - z * (1 - u) ^ 2) :
    let t := i12HSR1PosT u z
    (((i12HSR1PosJ u z : ℝ) : ℂ)) * i12Wt ε c t u *
        ((1 - u * t : ℝ) : ℂ) ^ (1 - 3 * ε) *
        i12Phi0 ε (u * t / (1 - u * t)) ((1 - u) * c) =
      i12HSR1Mellin ε c z * i12HSURaw ε z u := by
  let A := 1 + z * (1 - u)
  have hu₁ : 0 < 1 - u := sub_pos.mpr hu.2
  have hA : 0 < A := by dsimp [A]; positivity
  have he : u * A - z * (1 - u) = u - z * (1 - u) ^ 2 := by dsimp [A]; ring
  have h := i12HSR1_weight_transport ε hc hz hu hA (by rwa [he])
  dsimp only at h ⊢
  let t := i12HSR1PosT u z
  change (((i12HSR1PosJ u z : ℝ) : ℂ)) * i12Wt ε c t u *
    ((1 - u * t : ℝ) : ℂ) ^ (1 - 3 * ε) *
    i12Phi0 ε (u * t / (1 - u * t)) ((1 - u) * c) = _
  have ht : 1 - u * t = A⁻¹ := by
    dsimp [t, i12HSR1PosT, A]
    field_simp [hu.1.ne', show 1 + z * (1 - u) ≠ 0 from hA.ne']
    ring
  have hPhi := i12Phi0_mul_mul ε (mul_pos hu₁ hc) (div_pos hz hc) (by norm_num : (0 : ℝ) < 1)
  have e : (1 - u) * c * (z / c) = u * t / (1 - u * t) := by
    rw [ht]
    dsimp [t, i12HSR1PosT, A]
    field_simp [hc.ne', hu.1.ne', show 1 + z * (1 - u) ≠ 0 from hA.ne']
  rw [e, mul_one] at hPhi
  rw [hPhi, ht]
  unfold i12HSR1Mellin i12HSURaw
  change _ = _ * ((A : ℂ) ^ (2 * ε - 2) *
    ((u - z * (1 - u) ^ 2 : ℝ) : ℂ) ^ (-ε))
  rw [← he]
  change (((1 - u) / (u * A ^ 2) : ℝ) : ℂ) * i12Wt ε c t u *
      ((A⁻¹ : ℝ) : ℂ) ^ (1 - 3 * ε) *
      ((((1 - u) * c : ℝ) : ℂ) ^ (-3 * ε) * i12Phi0 ε (z / c) 1) = _
  dsimp only [t, i12HSR1PosT]
  rw [← mul_assoc, h]
  ring

/-- Exact pointwise transport of the negative `Φ₀` contribution of `R₁`. -/
theorem i12HSR1Neg_transport (ε : ℂ) {c z u : ℝ} (hc : 0 < c) (hz : 0 < z)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hb : 0 < u - z * (1 - u)) :
    let t := i12HSR1NegT u z
    (((1 - u) / u : ℝ) : ℂ) * i12Wt ε c t u * i12Phi0 ε (u * t) ((1 - u) * c) =
      i12HSR1Mellin ε c z * ((u - z * (1 - u) : ℝ) : ℂ) ^ (-ε) := by
  let t := i12HSR1NegT u z
  have hu₁ : 0 < 1 - u := sub_pos.mpr hu.2
  have h := i12HSR1_weight_transport ε hc hz hu (A := 1) (by norm_num) (by simpa using hb)
  dsimp only at h ⊢
  simp only [one_pow, mul_one, inv_one, ofReal_one, one_cpow] at h
  change (((1 - u) / u : ℝ) : ℂ) * i12Wt ε c t u * _ = _
  have hPhi := i12Phi0_mul_mul ε (mul_pos hu₁ hc) (div_pos hz hc) (by norm_num : (0 : ℝ) < 1)
  have e : (1 - u) * c * (z / c) = u * t := by
    dsimp [t, i12HSR1NegT]
    field_simp [hc.ne', hu.1.ne']
  rw [e, mul_one] at hPhi
  rw [hPhi, ← mul_assoc, i12HSR1Mellin]
  dsimp only [t, i12HSR1NegT]
  rw [h]
  ring

end QED.ThreeLoopD
