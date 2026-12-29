/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointBasisFlow
public import QED.FourLoop.GroupV.OtherFive.JointStart
public import QED.FourLoop.GroupV.OtherFive.JointBasisEnds
public import QED.FourLoop.GroupV.OtherFive.JointOpenPath

/-!
# A sufficient numerical target with no extra constant evaluations

These tolerances are an option for the row search. Tighter estimates
in one part can be traded for a larger error elsewhere using `DirectRow`.
The tests here account for all rounding, including the choice of centre.
-/

open Finset Filter Topology

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Basis

/-- Only a shell entry can have a nonzero rounding tolerance. -/
theorem rounded_support {p : ℤ} (i : Fin 857) (h : Rounded.tolerance p i ≠ 0) :
    OtherFive.fnConv i = true := by
  obtain ⟨j, rfl⟩ := Rounded.supported h
  exact final_converges j

/-- Locations of the six possible nonzero constants in the order of the path. -/
theorem constant_ids :
    ([0, 1, 11, 67, 68, 134] : List (Fin 857)).map pathName =
      [700001, 700002, 700008, 106952, 106953, 700033] := by decide +kernel

/-- Upper bounds on the five additional constants, in that exact order. -/
theorem extra_bounds :
    ([1, 11, 67, 68, 134] : List (Fin 857)).map B =
      [1160, 9367, 238278, 475940, 1648700] := by decide +kernel

/-- A complete sufficient error test if the five extra weights are small.
The loss on all 857 initial entries and the five extra weights together
then uses less than seven thousandths of the joint error allowance. -/
theorem allowance {v cost : ℚ} {w : Fin 857 → ℚ} (hw : ∀ i ∈ extra, |w i| ≤ 1 / 10 ^ 54)
    (h : cost + |w 0 / 16 - 196608 * v| ≤ 993 / 1000 * (196608 * (8 / 10 ^ 51))) :
    1 / ((10 ^ 64 : ℤ) : ℚ) * sumBound + cost + ∑ i ∈ extra, |w i| * B i +
      |w 0 / 16 - 196608 * v| ≤ 196608 * (8 / 10 ^ 51) := by
  have ha : 1 / ((10 ^ 64 : ℤ) : ℚ) * sumBound < 196608 * (8 / 10 ^ 51) / 200 := by
    decide +kernel
  have hb := far_tolerance hw
  rw [rad_sum] at hb
  linarith only [ha, hb, h]

/-- Construct the scalar row from the test of the leading digits, the
two limits and a single comparison of rational numbers. -/
noncomputable def rowOfSmall {c : ℕ → ℕ → ℚ} {v : ℚ} {y : ℕ → ℤ} {d : ℤ}
    (R : Rounded y d (10 ^ 64)) (hc : ∀ j : Fin 283, c j 0 = (y j : ℚ) / d)
    (F : Flow G) (first : F.L 0 = ∑ i, (R.w i : ℝ) * G 0 i)
    {w : Fin 857 → ℚ} (last : F.L F.N = ∑ i, (w i : ℝ) * constant i)
    (hw : ∀ i ∈ extra, |w i| ≤ 1 / 10 ^ 54)
    (h : F.cost + |w 0 / 16 - 196608 * v| ≤ 993 / 1000 * (196608 * (8 / 10 ^ 51))) :
    DirectRow c v (8 / 10 ^ 51) where
  path := F
  start := R.w
  η := Rounded.tolerance (10 ^ 64)
  tolerance := 1 / ((10 ^ 64 : ℤ) : ℚ)
  small := R.small
  supported := rounded_support
  first := first
  weights := R.weights hc
  w := w
  a := 0
  b := B
  last := last
  limits i _ _ := by
    have h1 := at_one i
    rw [value_pos i one_pos] at h1
    simpa only [G, Pi.zero_apply, Rat.cast_zero, sub_zero] using h1
  error := by simpa only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero] using allowance hw h

/-- A rounded row with support checked on the 283 shell positions has no
initial weight at an index lacking a shell value. -/
theorem rounded_off {y : ℕ → ℤ} {d p : ℤ} (R : Rounded y d p) (i : Fin 857)
    (h : OtherFive.fnConv i = false) : R.w i = 0 := by
  have hx : R.x i = 0 := (R.support i).resolve_right fun hi => by
    have he := final_converges ⟨R.index i, hi.1⟩
    change OtherFive.fnConv (shellSlot (R.index i)) = true at he
    rw [hi.2, h] at he
    contradiction
  rw [Rounded.w, hx, Int.cast_zero, zero_div]

/-- Initial scalar equality for `rowOfSmall`, using the endpoint tests on the
first segment. Values at nonconvergent indices are irrelevant. -/
theorem initial_eq (P : OpenPath G) {y : ℕ → ℤ} {d p : ℤ} (R : Rounded y d p)
    (h0 : (P.leg 0 (Nat.zero_le _)).W.l = 𝓝[>] (0 : ℝ))
    (on : ∀ i : Fin 857, OtherFive.fnConv i = true →
      Tendsto (fun t => (P.leg 0 (Nat.zero_le _)).w t i) (𝓝[>] 0) (𝓝 (R.w i : ℝ)))
    (edge : ∀ i : Fin 857, OtherFive.fnConv i = false →
      ∃ a, 1 / 16 < a ∧ Growth (𝓝[>] 0) (fun t => (P.leg 0 (Nat.zero_le _)).w t i) a) :
    P.flow.L 0 = ∑ i, (R.w i : ℝ) * G 0 i := by
  rw [P.first]
  have ht := start_limit (w := (P.leg 0 (Nat.zero_le _)).w) (rounded_off R) on edge
  have hl := (P.leg 0 (Nat.zero_le _)).close.left
  change Tendsto _ (P.leg 0 (Nat.zero_le _)).W.l _ at hl
  rw [h0] at hl
  exact tendsto_nhds_unique hl ht

/-- Final scalar equality for `rowOfSmall` with only six limiting weights. -/
theorem final_eq (P : OpenPath G) {w : Fin 857 → ℚ}
    (htop : (P.leg P.N le_rfl).W.r = atTop)
    (on : ∀ i : Fin 857, OtherFive.fnCst i = true →
      Tendsto (fun t => (P.leg P.N le_rfl).w t i) atTop (𝓝 (w i : ℝ)))
    (rate : ∀ i : Fin 857, OtherFive.fnCst i = false →
      Growth atTop (fun t => (P.leg P.N le_rfl).w t i) (farPower i)) :
    P.flow.L P.flow.N = ∑ i, (w i : ℝ) * constant i := by
  rw [P.last]
  have ht := finish_limit (w := (P.leg P.N le_rfl).w) (u := w) on rate
  have hr := (P.leg P.N le_rfl).close.right
  change Tendsto _ (P.leg P.N le_rfl).W.r _ at hr
  rw [htop] at hr
  exact tendsto_nhds_unique hr ht

/-- An interval in the units of the row, with only five entries in its radius.
The input values are the actual generated functions evaluated at one. -/
theorem far_interval {w a b : Fin 857 → ℚ}
    (h : ∀ i ∈ extra, w i ≠ 0 → |G 1 i - a i| ≤ b i) :
    |∑ i, (w i : ℝ) * constant i -
      ((w 0 / 16 + ∑ i ∈ extra, w i * a i : ℚ) : ℝ)| ≤
        ((∑ i ∈ extra, |w i| * b i : ℚ) : ℝ) := by
  have hi : ∀ i ∈ extra, w i ≠ 0 → |model.value 1 i - a i| ≤ b i := by
    intro i he hw
    rw [value_pos i one_pos]
    exact h i he hw
  rw [← centre_sum, ← rad_sum]
  exact weighted_error (far_limit hi)

/-- A limiting weight at the tadpole and zero weights at the other five
constants determine the exact far value. No subleading constant enters. -/
theorem tadpole_limit {w : ℝ → Fin 857 → ℝ} {c : ℚ}
    (on : ∀ i : Fin 857, OtherFive.fnCst i = true →
      Tendsto (fun t => w t i) atTop (𝓝 (if i = 0 then (c : ℝ) else 0)))
    (rate : ∀ i : Fin 857, OtherFive.fnCst i = false →
      Growth atTop (fun t => w t i) (farPower i)) :
    Tendsto (pairing w G) atTop (𝓝 ((c / 16 : ℚ) : ℝ)) := by
  let u (i : Fin 857) : ℚ := if i = 0 then c else 0
  have he : ∀ i ∈ extra, u i = 0 := by
    intro i hi
    have hn : i ≠ 0 := by
      rintro rfl
      exact (show (0 : Fin 857) ∉ extra by decide) hi
    exact ite_eq_right hn
  have ht := finish_limit (w := w) (u := u) (fun i hi => by
    by_cases h : i = 0 <;> simpa [u, h] using on i hi) rate
  rw [exact_far he] at ht
  simpa only [u, ite_eq_left rfl] using ht

end QED.FourLoop.GroupV.OtherFive.Basis
