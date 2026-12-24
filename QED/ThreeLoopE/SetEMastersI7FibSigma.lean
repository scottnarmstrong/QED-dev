/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibChart
import QED.Polylog.ExtraIntegrals

/-!
# The innermost density of the I7 fiber in linear logarithms

Over the half-line every argument of the innermost density is its value at `g = 0` times
`(1 + g / u) / (1 + g)` with a positive root parameter `u`. The dilogarithm has argument `q`, and
`1 - q` is the inverse of the argument of the logarithm `L`, so its derivative is elementary.
The partial fractions of the second integration are recorded at the end.
-/

public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The four root parameters of the innermost integration. -/
@[expose] noncomputable def i7FibU₁ (s a z : ℝ) : ℝ :=
  a * (s + 1) / ((1 + z) * (a * s + a + s))

@[expose, inherit_doc i7FibU₁] noncomputable def i7FibU₂ (s a z : ℝ) : ℝ :=
  a * (s + 1) / (a * s + a * z + a + z + 1)

@[expose, inherit_doc i7FibU₁] noncomputable def i7FibU₃ (s a z : ℝ) : ℝ :=
  a * (s + 1) ^ 2 / (a * s ^ 2 + a * s * z + 2 * a * s + a * z + a + s * z + s)

@[expose, inherit_doc i7FibU₁] noncomputable def i7FibU₄ (s a z : ℝ) : ℝ :=
  a ^ 2 * z * (s + 1) /
    ((1 + z) * (a ^ 2 * s * z + a ^ 2 * z + 2 * a * s * z + a * z + s * z + s))

/-- The logarithm `log (1 + g / u)`. -/
@[expose] noncomputable def i7FibLog (u g : ℝ) : ℝ := log (1 + g / u)

/-- The argument of the dilogarithm at `g = 0`. -/
@[expose] noncomputable def i7FibQ₀ (s a z : ℝ) : ℝ :=
  s * (1 + z) / (a * s * z + a * z + s * z + s)

/-- The argument of the dilogarithm. -/
@[expose] noncomputable def i7FibQ (s a z g : ℝ) : ℝ :=
  i7FibQ₀ s a z * (1 + g) ^ 2 / ((1 + g / i7FibU₁ s a z) * (1 + g / i7FibU₂ s a z))

/-- The logarithm `L` of the density. -/
@[expose] noncomputable def i7FibL (s a z g : ℝ) : ℝ :=
  log (1 + i7FibV s a z) - log (i7FibV s a z) + i7FibLog (i7FibU₁ s a z) g +
    i7FibLog (i7FibU₂ s a z) g - i7FibLog (i7FibU₃ s a z) g - i7FibLog (i7FibU₄ s a z) g

/-- The logarithm `H` of the density. -/
@[expose] noncomputable def i7FibH (s a z g : ℝ) : ℝ :=
  3 * i7FibLog (i7FibU₁ s a z) g + 2 * i7FibLog 1 g - log g - 4 * i7FibLog (i7FibU₄ s a z) g +
    (4 * log (1 + i7FibV s a z) - 5 * log (i7FibV s a z) - log (i7FibTop s a z) -
      2 * log (i7FibB s) + 2 * log (a * i7FibB s / (a + i7FibB s) ^ 2))

/-- The logarithm of `q`. -/
@[expose] noncomputable def i7FibLogQ (s a z g : ℝ) : ℝ :=
  2 * i7FibLog 1 g - log (1 + i7FibV s a z) - i7FibLog (i7FibU₁ s a z) g -
    i7FibLog (i7FibU₂ s a z) g

section

variable {s a z : ℝ}

theorem i7FibU₁_pos (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) : 0 < i7FibU₁ s a z := by
  unfold i7FibU₁; positivity

theorem i7FibU₂_pos (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) : 0 < i7FibU₂ s a z := by
  unfold i7FibU₂; positivity

theorem i7FibU₃_pos (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) : 0 < i7FibU₃ s a z := by
  unfold i7FibU₃; positivity

theorem i7FibU₄_pos (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) : 0 < i7FibU₄ s a z := by
  unfold i7FibU₄; positivity

theorem i7FibV_eq (hs : 0 < s) (hz : 0 < z) :
    i7FibV s a z = a * z * (s + 1) / (s * (1 + z)) := by
  unfold i7FibV i7FibMap i7FibB
  field_simp
  ring

theorem i7FibV_pos (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) : 0 < i7FibV s a z := by
  rw [i7FibV_eq hs hz]; positivity

theorem i7FibTop_eq_div (hs : 0 < s) (ha : 0 < a) :
    i7FibTop s a z = (a * s * z + a * z + s * z + s) / (a * s) := by
  unfold i7FibTop i7FibB
  field_simp
  ring

/-- The four linear arguments of the density, normalized at `g = 0`. -/
private theorem i7Fib_args (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 < g) :
    1 + i7FibB s * i7FibMap (i7FibTop s a z) g = (1 + g / i7FibU₁ s a z) / (1 + g) ∧
    1 + i7FibV s a z + (1 - i7FibB s) * (1 + i7FibB s * i7FibV s a z) *
      i7FibMap (i7FibTop s a z) g =
        (1 + i7FibV s a z) * ((1 + g / i7FibU₂ s a z) / (1 + g)) ∧
    1 + i7FibB s * (1 - i7FibB s) * i7FibMap (i7FibTop s a z) g =
      (1 + g / i7FibU₃ s a z) / (1 + g) ∧
    i7FibV s a z + (1 + i7FibB s * i7FibV s a z) * i7FibMap (i7FibTop s a z) g =
      i7FibV s a z * ((1 + g / i7FibU₄ s a z) / (1 + g)) := by
  rw [i7FibTop_eq_div hs ha, i7FibV_eq hs hz]
  unfold i7FibMap i7FibB i7FibU₁ i7FibU₂ i7FibU₃ i7FibU₄
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem i7FibQ₀_eq (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    i7FibQ₀ s a z = (1 + i7FibV s a z)⁻¹ := by
  rw [i7FibV_eq hs hz]
  unfold i7FibQ₀
  field_simp
  ring

/-- **The innermost density in linear logarithms.** -/
theorem i7Fib_density_eq (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 < g) :
    i7FibDensity s a z g = (1 + z) / a ^ 2 / (1 + g) ^ 2 *
      (i7FibH s a z g * i7FibL s a z g + Li₂ (i7FibQ s a z g) -
        i7FibLogQ s a z g * i7FibL s a z g - 2 * i7FibL s a z g ^ 2) := by
  obtain ⟨e1, e2, e3, e4⟩ := i7Fib_args hs ha hz hg
  have p1 := i7FibU₁_pos hs ha hz
  have p2 := i7FibU₂_pos hs ha hz
  have p3 := i7FibU₃_pos hs ha hz
  have p4 := i7FibU₄_pos hs ha hz
  have pV := i7FibV_pos hs ha hz
  have pm := i7FibTop_pos hs ha hz
  have hpre : i7FibTop s a z / (1 + g) ^ 2 / (a * (1 + i7FibV s a z)) =
      (1 + z) / a ^ 2 / (1 + g) ^ 2 := by
    rw [i7FibTop_eq_div hs ha, i7FibV_eq hs hz]
    field_simp
    ring
  have hq : 1 / ((1 + g / i7FibU₁ s a z) / (1 + g) *
      ((1 + i7FibV s a z) * ((1 + g / i7FibU₂ s a z) / (1 + g)))) = i7FibQ s a z g := by
    rw [i7FibQ, i7FibQ₀_eq hs ha hz]
    field_simp
  have n0 : (1 : ℝ) + g ≠ 0 := by positivity
  have n1 : 1 + g / i7FibU₁ s a z ≠ 0 := by positivity
  have n2 : 1 + g / i7FibU₂ s a z ≠ 0 := by positivity
  have n3 : 1 + g / i7FibU₃ s a z ≠ 0 := by positivity
  have n4 : 1 + g / i7FibU₄ s a z ≠ 0 := by positivity
  have nV : 1 + i7FibV s a z ≠ 0 := by positivity
  have l1 := log_div n1 n0
  have l2 : log ((1 + i7FibV s a z) * ((1 + g / i7FibU₂ s a z) / (1 + g))) = _ :=
    log_mul nV (div_ne_zero n2 n0)
  have l3 := log_div n3 n0
  have l4 : log (i7FibV s a z * ((1 + g / i7FibU₄ s a z) / (1 + g))) = _ :=
    log_mul pV.ne' (div_ne_zero n4 n0)
  rw [log_div n2 n0] at l2
  rw [log_div n4 n0] at l4
  have hσ : log (i7FibMap (i7FibTop s a z) g) = log (i7FibTop s a z) + (log g - log (1 + g)) := by
    rw [i7FibMap, log_mul pm.ne' (div_ne_zero hg.ne' n0), log_div hg.ne' n0]
  have hL := log_div (mul_ne_zero (div_ne_zero n1 n0) (mul_ne_zero nV (div_ne_zero n2 n0)))
    (mul_ne_zero (div_ne_zero n3 n0) (mul_ne_zero pV.ne' (div_ne_zero n4 n0)))
  rw [log_mul (div_ne_zero n1 n0) (mul_ne_zero nV (div_ne_zero n2 n0)),
    log_mul (div_ne_zero n3 n0) (mul_ne_zero pV.ne' (div_ne_zero n4 n0)), l1, l2, l3, l4] at hL
  have hQ : log (i7FibQ s a z g) = -(log (1 + g / i7FibU₁ s a z) - log (1 + g) +
      (log (1 + i7FibV s a z) + (log (1 + g / i7FibU₂ s a z) - log (1 + g)))) := by
    rw [← hq, one_div, log_inv, log_mul (div_ne_zero n1 n0) (mul_ne_zero nV (div_ne_zero n2 n0)),
      l1, l2]
  rw [i7FibDensity, i7d1LinDensity]
  rw [e1, e2, e3, e4, hL, hq, hQ, hσ, l1, l4, ← hpre]
  unfold i7FibH i7FibL i7FibLogQ i7FibLog
  rw [div_one]
  ring

/-- `1 - q` in terms of the four linear arguments. -/
theorem i7Fib_one_sub_q (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 ≤ g) :
    1 - i7FibQ s a z g = i7FibV s a z / (1 + i7FibV s a z) *
      ((1 + g / i7FibU₃ s a z) * (1 + g / i7FibU₄ s a z)) /
        ((1 + g / i7FibU₁ s a z) * (1 + g / i7FibU₂ s a z)) := by
  rw [i7FibQ, i7FibQ₀_eq hs ha hz, i7FibV_eq hs hz]
  unfold i7FibU₁ i7FibU₂ i7FibU₃ i7FibU₄
  field_simp
  ring

theorem i7Fib_q_mem (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 ≤ g) :
    i7FibQ s a z g ∈ Ioo (0 : ℝ) 1 := by
  have p1 := i7FibU₁_pos hs ha hz
  have p2 := i7FibU₂_pos hs ha hz
  have p3 := i7FibU₃_pos hs ha hz
  have p4 := i7FibU₄_pos hs ha hz
  have pV := i7FibV_pos hs ha hz
  constructor
  · unfold i7FibQ i7FibQ₀
    positivity
  · have h := i7Fib_one_sub_q hs ha hz hg
    have : 0 < 1 - i7FibQ s a z g := by rw [h]; positivity
    linarith

/-- The logarithm `L` is `-log (1 - q)`. -/
theorem i7Fib_log_one_sub_q (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 ≤ g) :
    -log (1 - i7FibQ s a z g) = i7FibL s a z g := by
  have p1 := i7FibU₁_pos hs ha hz
  have p2 := i7FibU₂_pos hs ha hz
  have p3 := i7FibU₃_pos hs ha hz
  have p4 := i7FibU₄_pos hs ha hz
  have pV := i7FibV_pos hs ha hz
  rw [i7Fib_one_sub_q hs ha hz hg, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  unfold i7FibL i7FibLog
  ring

/-- The dilogarithm of `q` has a derivative without dilogarithms. -/
theorem i7Fib_hasDerivAt_Li₂_q (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 < g) :
    HasDerivAt (fun g => Li₂ (i7FibQ s a z g))
      (i7FibL s a z g * (2 / (g + 1) - 1 / (g + i7FibU₁ s a z) - 1 / (g + i7FibU₂ s a z))) g := by
  have p1 := i7FibU₁_pos hs ha hz
  have p2 := i7FibU₂_pos hs ha hz
  have hq := i7Fib_q_mem hs ha hz hg.le
  have hd : HasDerivAt (i7FibQ s a z) (i7FibQ s a z g *
      (2 / (g + 1) - 1 / (g + i7FibU₁ s a z) - 1 / (g + i7FibU₂ s a z))) g := by
    have h0 := (((hasDerivAt_id' g).const_add 1).pow 2).const_mul (i7FibQ₀ s a z)
    have h1 := ((hasDerivAt_id' g).div_const (i7FibU₁ s a z)).const_add 1
    have h2 := ((hasDerivAt_id' g).div_const (i7FibU₂ s a z)).const_add 1
    have hn : (1 + g / i7FibU₁ s a z) * (1 + g / i7FibU₂ s a z) ≠ 0 := by positivity
    refine (h0.div (h1.mul h2) hn).congr_deriv ?_
    unfold i7FibQ
    simp only [Pi.pow_apply, Pi.mul_apply]
    field_simp
    ring
  refine ((hasDerivAt_Li₂' hq).comp g hd).congr_deriv ?_
  rw [← i7Fib_log_one_sub_q hs ha hz hg.le]
  have := hq.1.ne'
  field_simp

/-! ### Partial fractions of the second integration -/

/-- The common prefactor of the first two integrations. -/
theorem i7Fib_jac_mul (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    i7FibJac s a z * ((1 + z) / a ^ 2) = (s + 1) / (a * s) * (1 / (z + 1)) := by
  unfold i7FibJac i7FibB
  field_simp
  ring

theorem i7Fib_partial_one (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    i7FibJac s a z * ((1 + z) / a ^ 2) * (1 / (1 - i7FibU₁ s a z)) =
      (s + 1) / (a * s) * (1 / (z + s / (a * s + a + s))) := by
  have h : 1 - i7FibU₁ s a z = (a * s * z + a * z + s * z + s) /
      ((1 + z) * (a * s + a + s)) := by
    unfold i7FibU₁; field_simp; ring
  rw [i7Fib_jac_mul hs ha hz, h]
  field_simp
  ring

theorem i7Fib_partial_two (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    i7FibJac s a z * ((1 + z) / a ^ 2) * (1 / (1 - i7FibU₂ s a z)) =
      (s + 1) / (a * s) * ((s + 1) * (1 / (z + 1 / (a + 1))) - s * (1 / (z + 1))) := by
  have h : 1 - i7FibU₂ s a z = (a * z + z + 1) / (a * s + a * z + a + z + 1) := by
    unfold i7FibU₂; field_simp; ring
  rw [i7Fib_jac_mul hs ha hz, h]
  field_simp
  ring

theorem i7Fib_partial_three (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    i7FibJac s a z * ((1 + z) / a ^ 2) * (1 / (1 - i7FibU₃ s a z)) =
      (s + 1) / (a * s) * ((s + 1) * (1 / (z + s / (a * s + a + s))) - s * (1 / (z + 1))) := by
  have h : 1 - i7FibU₃ s a z = (a * s * z + a * z + s * z + s) /
      (a * s ^ 2 + a * s * z + 2 * a * s + a * z + a + s * z + s) := by
    unfold i7FibU₃; field_simp; ring
  rw [i7Fib_jac_mul hs ha hz, h]
  field_simp
  ring

theorem i7Fib_partial_four (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    i7FibJac s a z * ((1 + z) / a ^ 2) * (1 / (1 - i7FibU₄ s a z)) =
      (s + 1) / (a * s) * ((s + 1) * (1 / (z + 1 / (a + 1))) -
        s * (1 / (z + s / (a * s + a + s)))) := by
  have h : 1 - i7FibU₄ s a z = (a * z + z + 1) * (a * s * z + a * z + s * z + s) /
      ((1 + z) * (a ^ 2 * s * z + a ^ 2 * z + 2 * a * s * z + a * z + s * z + s)) := by
    unfold i7FibU₄; field_simp; ring
  rw [i7Fib_jac_mul hs ha hz, h]
  field_simp
  ring

end

end QED.ThreeLoopE
