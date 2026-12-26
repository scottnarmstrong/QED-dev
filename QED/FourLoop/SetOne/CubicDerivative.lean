/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndDeriv.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp logarithmic derivative estimate for the triply marked line
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)

theorem hasDerivAt_line3 {m mγ Λ T s : ℝ}
    (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : 0 < Λ) (hT : 0 < T) (hs : 0 < s) :
    HasDerivAt (line3 m mγ Λ T)
      (line3 m mγ Λ T s *
        (3 * (mγ ^ 2 / (s + mγ ^ 2)) - 3 * (s / (s + Λ ^ 2)) -
          s / (s + T * m ^ 2)) / s) s := by
  have ha : 0 < s + mγ ^ 2 := by positivity
  have hb : 0 < s + Λ ^ 2 := by positivity
  have hc : 0 < s + T * m ^ 2 := by positivity
  have hl := ((hasDerivAt_id' s).div ((hasDerivAt_id' s).add_const (mγ ^ 2)) ha.ne').pow 3
  have hr := (hasDerivAt_const s (|Λ^2-mγ^2|^3)).div
    (((hasDerivAt_id' s).add_const (T*m^2)).mul (((hasDerivAt_id' s).add_const (Λ^2)).pow 3))
    (mul_ne_zero hc.ne' (pow_ne_zero 3 hb.ne'))
  convert hl.mul hr using 1
  · rfl
  simp only [line3,Pi.mul_apply,Pi.pow_apply,Pi.div_apply,show (3-1 : ℕ) = 2 by decide,Nat.cast_ofNat]
  generalize |Λ ^ 2 - mγ ^ 2| = r
  generalize mγ^2 = a at *
  generalize Λ^2 = b at *
  generalize T*m^2 = c at *
  field_simp
  ring

theorem cubic_bound {x y z d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hd : 0 ≤ d) (he : d+x+y = 1) :
    d^3 * |3*x - 3*y - z| ≤ 1 := by
  have he' : |3*x-3*y-z| ≤ 4 - 3*d := by
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  calc
    _ ≤ d^3 * (4 - 3*d) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ ≤ 1 := by nlinarith only [show 0 ≤ (1-d)^2 * (3*d^2+2*d+1) by positivity]

theorem sharp_derivative {m mγ Λ T s : ℝ}
    (hm : 0 < m) (hmγ : 0 < mγ) (hreg : mγ ≤ Λ) (hT : 0 < T) (hs : 0 < s) :
    s * |deriv (line3 m mγ Λ T) s| ≤ 1 / (s + T * m ^ 2) := by
  have hΛ := hmγ.trans_le hreg
  let x := mγ^2/(s+mγ^2)
  let y := s/(s+Λ^2)
  let z := s/(s+T*m^2)
  let d := s * photonD mγ Λ s
  have hd : 0 ≤ d := mul_nonneg hs.le
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (pow_le_pow_left₀ hmγ.le hreg 2) _)))
  have he : d+x+y = 1 := by
    unfold d x y photonD
    field_simp
    ring
  have h := cubic_bound (x:=x) (y:=y) (z:=z) (by unfold x; positivity) (by unfold y; positivity)
    (by unfold z; positivity)
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))) hd he
  rw [(hasDerivAt_line3 hm hmγ hΛ hT hs).deriv,abs_div,abs_mul,abs_of_pos hs,
    abs_of_nonneg (line3_nonneg hmγ hΛ hT hm hs.le),mul_div_cancel₀ _ hs.ne',
    original hmγ hreg hs.le,Same.Third.shape,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem mul_abs_deriv_line3_le {m mγ Λ T s : ℝ}
    (hm : 0 < m) (hmγ : 0 < mγ) (hreg : mγ ≤ Λ) (hT : 0 < T) (hs : 0 < s) :
    s * |deriv (line3 m mγ Λ T) s| ≤ 3 / (s + T * m ^ 2) :=
  (sharp_derivative hm hmγ hreg hT hs).trans (div_le_div_of_nonneg_right (by norm_num)
    (by positivity))

theorem abs_line3_sub_le {m mγ Λ T u v : ℝ}
    (hm : 0 < m) (hmγ : 0 < mγ) (hreg : mγ ≤ Λ) (hT : 0 < T)
    (hu : 0 < u) (huv : u ≤ v) :
    |line3 m mγ Λ T v - line3 m mγ Λ T u| ≤
      3 / (u * (u + T * m ^ 2)) * (v - u) := by
  have hx₀ {x : ℝ} (hx : x ∈ Icc u v) : 0 < x := hu.trans_le hx.1
  have hd : ∀ x ∈ Icc u v, DifferentiableAt ℝ (line3 m mγ Λ T) x := fun x hx =>
    (hasDerivAt_line3 hm hmγ (hmγ.trans_le hreg) hT (hx₀ hx)).differentiableAt
  have hb : ∀ x ∈ Icc u v, ‖deriv (line3 m mγ Λ T) x‖ ≤ 3 / (u * (u + T * m ^ 2)) := by
    intro x hx
    have h := mul_abs_deriv_line3_le hm hmγ hreg hT (hx₀ hx)
    have hx' : u + T * m ^ 2 ≤ x + T * m ^ 2 := add_le_add_left hx.1 _
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (3 / (x + T * m ^ 2)) / x := (le_div_iff₀ (hx₀ hx)).2 (by rwa [mul_comm])
      _ = 3 / (x * (x + T * m ^ 2)) := by rw [div_div, mul_comm x]
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul hx.1 hx' (by positivity) (hx₀ hx).le)
  have h := (convex_Icc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_deriv_le hd hb
    (left_mem_Icc.2 huv) (right_mem_Icc.2 huv)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] using h

end
end QED.ChainPilot.Cubic
end
