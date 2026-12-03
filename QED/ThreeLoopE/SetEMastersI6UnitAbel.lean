/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6UnitKernel
import QED.ThreeLoopE.SetEMastersI6Dilog

/-!
# Abel's decomposition of the constant-period kernel

The new square coordinates are \(p=xu\) and \(k=(1-x)/(1-p)\).
Abel's identity gives a balanced dilogarithm term, a single dilogarithm
at \(p(1-k)/(1-pk)\), and a logarithmic term with zero integral.
-/

public section

open Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The factor containing the two ordinary logarithms left in the original chart. -/
@[expose] noncomputable def i6UnitLogProduct (x u : ℝ) : ℝ :=
  (x / (1 - x)) * log u * log ((1 - x * (2 - x) * u) / (1 - u))

/-- The balanced dilogarithm term in the Abel coordinates. -/
@[expose] noncomputable def i6UnitAbelBalanced (p k : ℝ) : ℝ :=
  Li₂ ((1 - p) * k) - Li₂ (1 - p) - (Li₂ k - π ^ 2 / 6) +
    (Li₂ (p * k) - Li₂ p)

/-- The single dilogarithm argument in the Abel coordinates. -/
@[expose] noncomputable def i6UnitAbelZ (p k : ℝ) : ℝ := p * (1 - k) / (1 - p * k)

/-- The logarithmic term with vanishing integral in the Abel coordinates. -/
@[expose] noncomputable def i6UnitAbelLog (p k : ℝ) : ℝ :=
  (log (1 - p * k) - log (1 - p)) * (2 * log p - log (i6UnitAbelZ p k))

/-- The share coordinate in the Abel chart. -/
@[expose] def i6UnitAbelX (p k : ℝ) : ℝ := 1 - (1 - p) * k

/-- The share lies strictly above \(p\) on the Abel square. -/
theorem i6_unitAbelX_mem {p k : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    i6UnitAbelX p k ∈ Ioo p 1 := by
  have hp0 := sub_pos.mpr hp.2
  have hp1 := hp.1
  have h₁ := mul_lt_mul_of_pos_left hk.2 hp0
  have h₂ := mul_pos hp0 hk.1
  unfold i6UnitAbelX
  exact ⟨by linarith, by linarith⟩

/-- The transformed numerator, with the log product kept in the original coordinates. -/
theorem i6_unitKernel_abel {p k : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    let x := i6UnitAbelX p k
    let u := p / x
    i6ValueUnitNumerator x u - i6UnitLogProduct x u =
      2 * i6UnitAbelBalanced p k + 2 * Li₂ (i6UnitAbelZ p k) + i6UnitAbelLog p k := by
  dsimp only
  let x := i6UnitAbelX p k
  let u := p / x
  let A := 1 - p
  let Y := 1 - p * k
  let Z := i6UnitAbelZ p k
  have hp0 := hp.1
  have hk0 := hk.1
  have hA : 0 < A := sub_pos.mpr hp.2
  have hb : 0 < 1 - k := sub_pos.mpr hk.2
  have hpk : p * k < 1 := (mul_lt_mul_of_pos_left hk.2 hp.1).trans_le (by simpa using hp.2.le)
  have hY : 0 < Y := sub_pos.mpr hpk
  have hpx := i6_unitAbelX_mem hp hk
  have hx0 : 0 < x := hp.1.trans hpx.1
  have hu0 : 0 < u := by unfold u; positivity
  have hu1 : u < 1 := (div_lt_one hx0).2 hpx.1
  have hU : 0 < 1 - u := sub_pos.mpr hu1
  have hZ : 0 < Z := by unfold Z i6UnitAbelZ; exact div_pos (mul_pos hp0 hb) hY
  have hxu : x * u = p := by unfold u; field_simp
  have hxk : 1 - x = (1 - p) * k := by unfold x i6UnitAbelX; ring
  have hB : 1 - x * (2 - x) * u = A * Y := by
    rw [show x * (2 - x) * u = x * u * (2 - x) by ring, hxu]
    unfold x i6UnitAbelX A Y
    ring
  have hv : (1 - x * (2 - x) * u) / (1 - u) = x * Y / (1 - k) := by
    rw [hB]
    have he : 1 - u = A * (1 - k) / x := by
      unfold u
      apply (eq_div_iff hx0.ne').mpr
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hx0.ne']
      unfold x A i6UnitAbelX
      ring
    rw [he]
    field_simp
  have harg : 1 - x / (x * Y / (1 - k)) = k * (1 - p) / (1 - p * k) := by
    unfold Y
    field_simp
    ring
  have hR : x ^ 2 * u / (x * Y / (1 - k)) = Z := by
    rw [show x ^ 2 * u = x * (x * u) by ring, hxu]
    unfold Z i6UnitAbelZ Y
    field_simp
  have hlogs : log Z = log p + log (1 - k) - log Y := by
    unfold Z i6UnitAbelZ
    rw [log_div (mul_pos hp0 hb).ne' hY.ne', log_mul hp0.ne' hb.ne']
  have hAb := i6_dilog_abel hp hk
  change i6ValueUnitNumerator x u - i6UnitLogProduct x u = _
  unfold i6ValueUnitNumerator i6UnitLogProduct i6UnitAbelBalanced i6UnitAbelLog
  dsimp only
  rw [hv, harg, hR, hB, hxu, hxk, log_mul hA.ne' hY.ne']
  change 2 * (π ^ 2 / 6 + Li₂ ((1 - p) * k) - Li₂ (1 - p) -
      Li₂ (k * (1 - p) / (1 - p * k))) +
      (log A + log Y - 2 * log A) * log Z +
      x / ((1 - p) * k) * log u * log (x * Y / (1 - k)) -
      x / ((1 - p) * k) * log u * log (x * Y / (1 - k)) = _
  change Li₂ p + Li₂ k = Li₂ (p * k) + Li₂ Z +
    Li₂ (k * (1 - p) / (1 - p * k)) + (log A - log Y) * (log (1 - k) - log Y) at hAb
  change _ = 2 * (Li₂ ((1 - p) * k) - Li₂ A - (Li₂ k - π ^ 2 / 6) +
    (Li₂ (p * k) - Li₂ p)) + 2 * Li₂ Z + (log Y - log A) * (2 * log p - log Z)
  rw [hlogs]
  linear_combination 2 * hAb

end QED.ThreeLoopE
