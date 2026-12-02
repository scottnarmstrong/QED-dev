/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadPowerLogBound

/-!
# Set (d), master I₁₂: finite operations on endpoint expansions

Multiplication by powers, truncation by degree, and termwise
integration preserve the evaluations of finite power-log series.
-/

public section

open Set Real Filter Asymptotics
open scoped Topology

namespace QED.ThreeLoopD

/-- Multiply an endpoint term by a scalar times an ordinary power. -/
@[expose] def I12HSBadPowerLogTerm.shift (c : ℝ) (p : ℕ) (m : I12HSBadPowerLogTerm) :
    I12HSBadPowerLogTerm :=
  ⟨c * m.coeff, p + m.power, m.logPower⟩

theorem i12HSBadPowerLogEval_shift (c : ℝ) (p : ℕ) (ms : List I12HSBadPowerLogTerm) (t : ℝ) :
    i12HSBadPowerLogEval (ms.map (I12HSBadPowerLogTerm.shift c p)) t =
      c * t ^ p * i12HSBadPowerLogEval ms t := by
  induction ms with
  | nil => simp [i12HSBadPowerLogEval]
  | cons m ms ih =>
    simp only [i12HSBadPowerLogEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [I12HSBadPowerLogTerm.eval, I12HSBadPowerLogTerm.shift, pow_add]
    ring

/-- Truncate an expansion below power n. -/
@[expose] def i12HSBadPowerLogLow (n : ℕ) (ms : List I12HSBadPowerLogTerm) :
    List I12HSBadPowerLogTerm :=
  ms.filter fun m => decide (m.power < n)

/-- Terms of degree at least n. -/
@[expose] def i12HSBadPowerLogHigh (n : ℕ) (ms : List I12HSBadPowerLogTerm) :
    List I12HSBadPowerLogTerm :=
  ms.filter fun m => decide (n ≤ m.power)

theorem i12HSBadPowerLogEval_partition (n : ℕ) (ms : List I12HSBadPowerLogTerm) (t : ℝ) :
    i12HSBadPowerLogEval ms t = i12HSBadPowerLogEval (i12HSBadPowerLogLow n ms) t +
      i12HSBadPowerLogEval (i12HSBadPowerLogHigh n ms) t := by
  induction ms with
  | nil => simp [i12HSBadPowerLogEval, i12HSBadPowerLogLow, i12HSBadPowerLogHigh]
  | cons m ms ih =>
    by_cases h : m.power < n
    · have h' : ¬n ≤ m.power := not_le.mpr h
      simp [i12HSBadPowerLogEval, i12HSBadPowerLogLow, i12HSBadPowerLogHigh, h, h'] at ih ⊢
      rw [ih, add_assoc]
    · have h' : n ≤ m.power := le_of_not_gt h
      simp [i12HSBadPowerLogEval, i12HSBadPowerLogLow, i12HSBadPowerLogHigh, h, h'] at ih ⊢
      rw [ih]
      ac_rfl

/-- Antiderivative of the expansion divided by the endpoint distance. -/
@[expose] noncomputable def i12HSBadPowerLogIntegrate (ms : List I12HSBadPowerLogTerm) :
    List I12HSBadPowerLogTerm :=
  ms.flatMap fun m =>
    (i12HSBadPowerLogInt m.power m.logPower).map (I12HSBadPowerLogTerm.logScale m.coeff 0)

theorem hasDerivAt_i12HSBadPowerLogIntegrate (ms : List I12HSBadPowerLogTerm) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (i12HSBadPowerLogEval (i12HSBadPowerLogIntegrate ms))
      (i12HSBadPowerLogEval ms t / t) t := by
  induction ms with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0 : ℝ)) (0 / t) t
    rw [zero_div]
    exact hasDerivAt_const t 0
  | cons m ms ih =>
    have H := (hasDerivAt_i12HSBadPowerLogInt m.power m.logPower ht).const_mul m.coeff
    have H' := H.add ih
    convert H' using 1
    · funext u
      rw [i12HSBadPowerLogIntegrate, List.flatMap_cons, i12HSBadPowerLogEval_append,
        i12HSBadPowerLogEval_logScale, pow_zero, mul_one]
      rfl
    · change (m.eval t + i12HSBadPowerLogEval ms t) / t = _
      simp [I12HSBadPowerLogTerm.eval, add_div, mul_div_assoc]

theorem i12HSBadPowerLogIntegrate_positive (ms : List I12HSBadPowerLogTerm)
    (h : ∀ m ∈ ms, 0 < m.power) (u : I12HSBadPowerLogTerm)
    (hu : u ∈ i12HSBadPowerLogIntegrate ms) : 0 < u.power := by
  obtain ⟨m, hm, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  change 0 < v.power
  rw [i12HSBadPowerLogInt_power _ _ _ hv]
  exact h m hm

/-- Add a constant coefficient to an expansion. -/
@[expose] def i12HSBadPowerLogConstant (c : ℝ) : I12HSBadPowerLogTerm :=
  ⟨c, 0, 0⟩

theorem i12HSBadPowerLogEval_constant_cons (c : ℝ) (ms : List I12HSBadPowerLogTerm) (t : ℝ) :
    i12HSBadPowerLogEval (i12HSBadPowerLogConstant c :: ms) t =
      c + i12HSBadPowerLogEval ms t := by
  simp [i12HSBadPowerLogEval, i12HSBadPowerLogConstant, I12HSBadPowerLogTerm.eval]

/-- Multiply by a geometric polynomial in the endpoint distance. -/
@[expose] def i12HSBadPowerLogGeom (n : ℕ) (a b : ℝ) (ms : List I12HSBadPowerLogTerm) :
    List I12HSBadPowerLogTerm :=
  (List.range n).flatMap fun j =>
    ms.map (I12HSBadPowerLogTerm.shift (a * b ^ j) j)

theorem i12HSBadPowerLogEval_geom (n : ℕ) (a b : ℝ) (ms : List I12HSBadPowerLogTerm) (t : ℝ) :
    i12HSBadPowerLogEval (i12HSBadPowerLogGeom n a b ms) t =
      (∑ j ∈ Finset.range n, a * b ^ j * t ^ j) * i12HSBadPowerLogEval ms t := by
  induction n with
  | zero => simp [i12HSBadPowerLogGeom, i12HSBadPowerLogEval]
  | succ n ih =>
    rw [i12HSBadPowerLogGeom, List.range_succ, List.flatMap_append, i12HSBadPowerLogEval_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change i12HSBadPowerLogEval (i12HSBadPowerLogGeom n a b ms) t +
      i12HSBadPowerLogEval (ms.map (I12HSBadPowerLogTerm.shift (a * b ^ n) n)) t = _
    rw [ih, i12HSBadPowerLogEval_shift, Finset.sum_range_succ, add_mul]

/-- Integrate all terms up to degree n-1 after multiplication by a geometric polynomial. -/
@[expose] noncomputable def i12HSBadPowerLogGeomInt (n : ℕ) (a b : ℝ)
    (ms : List I12HSBadPowerLogTerm) : List I12HSBadPowerLogTerm :=
  i12HSBadPowerLogIntegrate
    ((i12HSBadPowerLogLow n (i12HSBadPowerLogGeom n a b ms)).map
      (I12HSBadPowerLogTerm.shift 1 1))

theorem hasDerivAt_i12HSBadPowerLogGeomInt (n : ℕ) (a b : ℝ) (ms : List I12HSBadPowerLogTerm)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (i12HSBadPowerLogEval (i12HSBadPowerLogGeomInt n a b ms))
      (i12HSBadPowerLogEval (i12HSBadPowerLogLow n (i12HSBadPowerLogGeom n a b ms)) t) t := by
  unfold i12HSBadPowerLogGeomInt
  refine (hasDerivAt_i12HSBadPowerLogIntegrate _ ht).congr_deriv ?_
  rw [i12HSBadPowerLogEval_shift, pow_one, one_mul, mul_div_cancel_left₀ _ ht.ne']

theorem tendsto_i12HSBadPowerLogGeomInt (n : ℕ) (a b : ℝ) (ms : List I12HSBadPowerLogTerm) :
    Tendsto (i12HSBadPowerLogEval (i12HSBadPowerLogGeomInt n a b ms)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_i12HSBadPowerLogEval_zero
  apply i12HSBadPowerLogIntegrate_positive
  intro m hm
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hm
  change 0 < 1 + u.power
  omega

end QED.ThreeLoopD
