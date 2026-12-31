module

public import QED.FourLoop.MuonTau.MassOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite mass differences of a positive spectral integral -/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.MuonTau

/-- Divided differences of a positive resolvent with spectral threshold `4`. -/
theorem resolvent_difference {a b c : ℝ} (ha : 4 ≤ a) (hb : 0 < b) (hc : b ≤ c) :
    (c - b) * (4 / (4 + c)) * (b / (b + a)) / b ≤
      c / (c + a) - b / (b + a) ∧
    c / (c + a) - b / (b + a) ≤ (c - b) * (c / (c + a)) / c := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := hb.trans_le hc
  have h1 : 4 / (4 + c) ≤ a / (a + c) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hc0.le]
  have h2 : a / (a + b) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h3 : c / (c + a) - b / (b + a) = (c - b) * a / ((b + a) * (c + a)) := by
    field_simp
    ring
  rw [h3]
  constructor
  · calc (c - b) * (4 / (4 + c)) * (b / (b + a)) / b
        = (c - b) / (b + a) * (4 / (4 + c)) := by field_simp
      _ ≤ (c - b) / (b + a) * (a / (a + c)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp; ring
  · calc (c - b) * a / ((b + a) * (c + a)) = (c - b) / (c + a) * (a / (a + b)) := by field_simp; ring
      _ ≤ (c - b) / (c + a) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp

/-- Integrating the resolvent inequality gives a finite-difference enclosure without any
regularity assumption on the mass derivative of the spectral integral. -/
theorem integral_resolvent_difference {a ρ : ℝ → ℝ} {b c : ℝ}
    (hb : 0 < b) (hc : b ≤ c)
    (ha : ∀ v ∈ Ioo (0 : ℝ) 1, 4 ≤ a v)
    (hρ : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ ρ v)
    (hi : IntervalIntegrable (fun v => ρ v * (b / (b + a v))) volume 0 1)
    (hj : IntervalIntegrable (fun v => ρ v * (c / (c + a v))) volume 0 1) :
    let I := fun u : ℝ => ∫ v in (0 : ℝ)..1, ρ v * (u / (u + a v))
    (c - b) * (4 / (4 + c)) * I b / b ≤ I c - I b ∧
      I c - I b ≤ (c - b) * I c / c := by
  dsimp
  have hc0 := hb.trans_le hc
  have hl := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hi.const_mul ((c - b) * (4 / (4 + c)) / b)) (hj.sub hi) fun v hv => by
      have h := mul_le_mul_of_nonneg_left (resolvent_difference (ha v hv) hb hc).1 (hρ v hv)
      calc (c - b) * (4 / (4 + c)) / b * (ρ v * (b / (b + a v)))
          = ρ v * ((c - b) * (4 / (4 + c)) * (b / (b + a v)) / b) := by ring
        _ ≤ ρ v * (c / (c + a v) - b / (b + a v)) := h
        _ = _ := by ring
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hj.sub hi)
    (hj.const_mul ((c - b) / c)) fun v hv => by
      have h := mul_le_mul_of_nonneg_left (resolvent_difference (ha v hv) hb hc).2 (hρ v hv)
      calc ρ v * (c / (c + a v)) - ρ v * (b / (b + a v))
          = ρ v * (c / (c + a v) - b / (b + a v)) := by ring
        _ ≤ ρ v * ((c - b) * (c / (c + a v)) / c) := h
        _ = _ := by ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hj hi] at hl
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hj hi] at hu
  constructor
  · convert hl using 1; ring
  · convert hu using 1; ring

end QED.FourLoop.MuonTau
end
