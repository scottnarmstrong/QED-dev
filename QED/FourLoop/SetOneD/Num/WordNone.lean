/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.NoneLabel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops without photon as combinations of values

`wordNone`: `insertOne` and `insertTwo` are explicit combinations of the labels with two lines and
the powers `(1, 1)`, `(1, 2)`, `(2, 2)`, and of the label with one line and the power `3`. With
`D = 1 + x (1 - x) s` the identity is `x (1 - x) s = D - 1`; therefore the coefficients have the
denominator `s`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.QuenchedLoop.Num

noncomputable section

namespace OneLoop

/-- The label with two lines of the powers `a` and `b`, at the external momentum. -/
def bubbleAt (a b : ℕ) : Point := ⟨⟨bubble, [a, b], []⟩, false⟩

/-- The label with one line of the power `n`. -/
def tadpoleAt (n : ℕ) : Point := ⟨⟨tadpole, [n], []⟩, true⟩

/-- The combination for one mass insertion. -/
def combOne : Comb := [(fun d s => 2 * (d - 1) * (4 - d) / (3 * s), bubbleAt 1 1),
  (fun d s => -(8 * (d - 1)) / (3 * s), bubbleAt 1 2),
  (fun d _ => -(4 * (d - 1)) / 9, tadpoleAt 3)]

/-- The combination for two mass insertions. -/
def combTwo : Comb := [(fun d s => (d - 1) * (4 - d) / (3 * s), bubbleAt 1 1),
  (fun d s => -(4 * (d - 1)) / (3 * s), bubbleAt 1 2),
  (fun d _ => -(4 * (d - 1)) / 3, bubbleAt 2 2),
  (fun d _ => 2 * (d - 1) * (5 - d) / 9, tadpoleAt 3)]

variable {d s : ℝ}

/-- The integral of a power over the fraction. -/
def power (s r : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, (1 + turnRate s x) ^ r

/-- The integral of a power with the weight `x (1 - x)`. -/
def moment (s r : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x * (1 - x) * (1 + turnRate s x) ^ r

theorem rate_line (s x : ℝ) : 1 + x * (1 - x) * s = 1 + turnRate s x := by
  rw [turnRate]
  ring

theorem power_int (hs : 0 ≤ s) (r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => f x * (1 + turnRate s x) ^ r) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  refine hf.continuousOn.mul (ContinuousOn.rpow_const ?_ fun x hx => .inl (base_pos hs hx).ne')
  simp only [turnRate]
  fun_prop

theorem power_int' (hs : 0 ≤ s) (r : ℝ) :
    IntervalIntegrable (fun x => (1 + turnRate s x) ^ r) volume 0 1 := by
  simpa using power_int hs r (f := fun _ => 1) continuous_const

theorem moment_int (hs : 0 ≤ s) (r : ℝ) :
    IntervalIntegrable (fun x => x * (1 - x) * (1 + turnRate s x) ^ r) volume 0 1 :=
  power_int hs r (f := fun x => x * (1 - x)) (by fun_prop)

theorem weight_integral : ∫ x in (0 : ℝ)..1, x * (1 - x) = 1 / 6 := by
  have h : ∀ x : ℝ, x * (1 - x) = x - x ^ 2 := fun x => by ring
  simp only [h]
  rw [intervalIntegral.integral_sub (by simp) (by simp)]
  simp
  norm_num

/-- `x (1 - x) s = D - 1`. -/
theorem moment_eq (hs : 0 ≤ s) (r : ℝ) : s * moment s r = power s (r + 1) - power s r := by
  rw [moment, power, power, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (power_int' hs _) (power_int' hs _)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [Real.rpow_add_one (base_pos hs hx).ne']
  rw [turnRate]
  ring

/-- The two lines may be exchanged. -/
theorem half_power (hs : 0 ≤ s) (r : ℝ) :
    ∫ x in (0 : ℝ)..1, (1 - x) * (1 + turnRate s x) ^ r = power s r / 2 := by
  have h1 : ∫ x in (0 : ℝ)..1, x * (1 + turnRate s x) ^ r =
      ∫ x in (0 : ℝ)..1, (1 - x) * (1 + turnRate s x) ^ r := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun x => x * (1 + turnRate s x) ^ r) 1
    rw [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show turnRate s (1 - x) = turnRate s x by rw [turnRate, turnRate]; ring]
  have h2 : (∫ x in (0 : ℝ)..1, x * (1 + turnRate s x) ^ r) +
      ∫ x in (0 : ℝ)..1, (1 - x) * (1 + turnRate s x) ^ r = power s r := by
    rw [← intervalIntegral.integral_add (power_int hs r (f := fun x => x) (by fun_prop))
      (power_int hs r (f := fun x => 1 - x) (by fun_prop)), power]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  linarith

/-! ### The four values -/

theorem gamma_two (h4 : d < 4) : Real.Gamma (2 - d / 2) * (2 - d / 2) = loopGamma d := by
  have h := Real.Gamma_add_one (s := 2 - d / 2) (by linarith)
  rw [show 2 - d / 2 + 1 = 3 - d / 2 by ring] at h
  rw [loopGamma, h, mul_comm]

theorem gamma_four (h4 : d < 4) : Real.Gamma (4 - d / 2) = (3 - d / 2) * loopGamma d := by
  have h := Real.Gamma_add_one (s := 3 - d / 2) (by linarith)
  rwa [show 3 - d / 2 + 1 = 4 - d / 2 by ring] at h

variable (h4 : d < 4)

include h4

theorem loopGamma_pos : 0 < loopGamma d := Real.Gamma_pos_of_pos (by linarith)

theorem val_tadpole : (tadpoleAt 3).val d s = 1 / 2 := by
  have h := tadpole_val (d := d) (s := 0) (n := 2) (by push_cast; linarith)
  have hg := loopGamma_pos h4
  change Label.val ⟨tadpole, [2 + 1], []⟩ d 0 / loopGamma d ^ 1 = _
  rw [h, show ((2 : ℕ) : ℝ) + 1 - d / 2 = 3 - d / 2 by push_cast; ring]
  change _ * loopGamma d / _ = _
  rw [pow_one, mul_div_cancel_right₀ _ hg.ne']
  norm_num

variable (hs : 0 ≤ s)

include hs

theorem val_one_one : (2 - d / 2) * (bubbleAt 1 1).val d s = power s (d / 2 - 2) := by
  have h := bubble_val (a := 0) (b := 0) (d := d) (by push_cast; linarith) hs
  have hg := loopGamma_pos h4
  have e : ∫ x in (0 : ℝ)..1, lineValue 0 0 d s x = power s (d / 2 - 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [lineValue]
  change _ * (Label.val ⟨bubble, [0 + 1, 0 + 1], []⟩ d s / loopGamma d ^ 1) = _
  rw [h, e, pow_one, show ((0 : ℕ) : ℝ) + (0 : ℕ) + 2 - d / 2 = 2 - d / 2 by push_cast; ring]
  rw [mul_div_assoc', div_eq_iff hg.ne', ← gamma_two h4]
  simp
  ring

theorem val_one_two : (bubbleAt 1 2).val d s = power s (d / 2 - 3) / 2 := by
  have h := bubble_val (a := 0) (b := 1) (d := d) (by push_cast; linarith) hs
  have hg := loopGamma_pos h4
  have e : ∫ x in (0 : ℝ)..1, lineValue 0 1 d s x = power s (d / 2 - 3) / 2 := by
    rw [← half_power hs]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [lineValue, pow_zero, pow_one, one_mul]
    rw [show d / 2 - (((0 : ℕ) : ℝ) + (1 : ℕ) + 2) = d / 2 - 3 by push_cast; ring]
  change Label.val ⟨bubble, [0 + 1, 1 + 1], []⟩ d s / loopGamma d ^ 1 = _
  rw [h, e, pow_one, show ((0 : ℕ) : ℝ) + (1 : ℕ) + 2 - d / 2 = 3 - d / 2 by push_cast; ring,
    div_eq_iff hg.ne', loopGamma]
  simp
  ring

theorem val_two_two : (bubbleAt 2 2).val d s = (3 - d / 2) * moment s (d / 2 - 4) := by
  have h := bubble_val (a := 1) (b := 1) (d := d) (by push_cast; linarith) hs
  have hg := loopGamma_pos h4
  have e : ∫ x in (0 : ℝ)..1, lineValue 1 1 d s x = moment s (d / 2 - 4) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [lineValue, pow_one]
    rw [show d / 2 - (((1 : ℕ) : ℝ) + (1 : ℕ) + 2) = d / 2 - 4 by push_cast; ring]
  change Label.val ⟨bubble, [1 + 1, 1 + 1], []⟩ d s / loopGamma d ^ 1 = _
  rw [h, e, pow_one, show ((1 : ℕ) : ℝ) + (1 : ℕ) + 2 - d / 2 = 4 - d / 2 by push_cast; ring,
    div_eq_iff hg.ne', gamma_four h4]
  simp
  ring

omit h4

theorem insertOne_eq : insertOne d s = 4 * (d - 1) / 3 * (moment s (d / 2 - 3) - 1 / 6) := by
  rw [insertOne, moment, ← weight_integral,
    ← intervalIntegral.integral_sub (moment_int hs _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [rate_line]
  ring

theorem insertTwo_eq : insertTwo d s = -(4 * (d - 1) / 3) *
    ((3 - d / 2) * moment s (d / 2 - 4) - 1 / 2 * moment s (d / 2 - 3) -
      (5 - d) / 2 * (1 / 6)) := by
  have h1 := (moment_int hs (d / 2 - 4)).const_mul (3 - d / 2)
  have h2 := (moment_int hs (d / 2 - 3)).const_mul (1 / 2)
  have h3 : IntervalIntegrable (fun x : ℝ => (5 - d) / 2 * (x * (1 - x))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h : (∫ x in (0 : ℝ)..1, x * (1 - x) * ((3 - d / 2) * (1 + x * (1 - x) * s) ^ (d / 2 - 4) -
      1 / 2 * (1 + x * (1 - x) * s) ^ (d / 2 - 3) - (5 - d) / 2)) =
      (3 - d / 2) * moment s (d / 2 - 4) - 1 / 2 * moment s (d / 2 - 3) -
        (5 - d) / 2 * (1 / 6) := by
    rw [moment, moment, ← weight_integral, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_sub (h1.sub h2) h3]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [rate_line]
    ring
  rw [insertTwo, h]

end OneLoop

open QED.FourLoop.QuenchedLoop.Num.OneLoop

/-- **The loops without photon are combinations of values.** -/
theorem wordNone : WordNone combOne combTwo := by
  have key {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : moment s (d / 2 - 3) =
      ((2 - d / 2) * (bubbleAt 1 1).val d s - 2 * (bubbleAt 1 2).val d s) / s := by
    rw [eq_div_iff hs.ne', mul_comm, moment_eq hs.le, val_one_one hd.2.1 hs.le,
      val_one_two hd.2.1 hs.le, show d / 2 - 3 + 1 = d / 2 - 2 by ring]
    ring
  constructor
  · intro d hd s hs
    have h := key hd hs
    have h0 := val_tadpole (s := s) hd.2.1
    simp only [combOne, Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [insertOne_eq hs.le, h0, h]
    field_simp
    ring
  · intro d hd s hs
    have h := key hd hs
    have h0 := val_tadpole (s := s) hd.2.1
    simp only [combTwo, Comb.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [insertTwo_eq hs.le, h0, val_two_two hd.2.1 hs.le, h]
    field_simp
    ring

end

end QED.FourLoop.QuenchedLoop.Num
end
