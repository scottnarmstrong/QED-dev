/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwoB.TwinStartNearEndOne
public import QED.FourLoop.SetTwoB.TwinStartNearEndTwo
public import QED.FourLoop.SetTwoB.TwinStartNearEndFour
public import QED.FourLoop.SetTwoB.TwinStartNearEndValue0
public import QED.FourLoop.SetTwoB.TwinStartNearEndValue1
public import QED.FourLoop.SetTwoB.TwinStartNearEndError0
public import QED.FourLoop.SetTwoB.TwinStartNearEndError1
public import QED.FourLoop.SetTwoB.TwinStartNearEndSystem
public import QED.FourLoop.SetTwoB.TwinStartNearEndLead

/-!
# The end t = s of the integration in t: all tests

The finite tests in the form which `start_values` uses.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.Start.NearData
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check
open QED.Quadrature.RegularEnd.Check.Data (Passed PassedRow PassedLead)

theorem data_n : data.n = 16 := rfl

/-- All tests of the matrices. -/
theorem passed : Passed data where
  width := by decide +kernel
  one :=
    fun _ hi _ hj =>
      all_sound (all_sound one (Nat.zero_le _) (by simpa [data_n] using hi))
        (Nat.zero_le _) (by simpa [data_n] using hj)
  two :=
    fun _ hi _ hj =>
      all_sound (all_sound two (Nat.zero_le _) (by simpa [data_n] using hi))
        (Nat.zero_le _) (by simpa [data_n] using hj)
  three :=
    fun _ hi _ hj =>
      all_sound (all_sound three (Nat.zero_le _) (by simpa [data_n] using hi))
        (Nat.zero_le _) (by simpa [data_n] using hj)
  row := fun _ hi => all_sound matrix_rows (Nat.zero_le _) (by simpa [data_n] using hi)
  den := den
  nil := nil_

/-- All tests of the row with the number `k`. -/
theorem passed_row (k : Fin 40) : PassedRow data (row k) where
  four :=
    fun _ hi _ hj =>
      all_sound (all_sound (all_sound four (Nat.zero_le _) (by simp)) (Nat.zero_le _) hi)
        (Nat.zero_le _) (by simpa [data_n] using hj)
  norm := all_sound norm (Nat.zero_le _) (by simp)

theorem value (k : Fin 40) : data.testValue (row k) (withResult startData (result k)) = true := by
  rcases lt_or_ge k.1 20 with h | h
  · exact all_sound value0 (Nat.zero_le _) (by simpa using h)
  · exact all_sound value1 h (by simp)

theorem error_input (k : Fin 40) :
    data.testError (row k) (withResult startData (result k)) (input k) = true := by
  rcases lt_or_ge k.1 20 with h | h
  · exact all_sound error0 (Nat.zero_le _) (by simpa using h)
  · exact all_sound error1 h (by simp)

/-- The inequalities of the rows. -/
theorem bound :
    ∀ k, RowTest data (row k) (withResult startData (result k)) (input k) (error k) := by
  decide +kernel

/-- **The end `t = s`**: all finite tests and inequalities. -/
theorem near : NearEnd data startData leadData row result input error where
  number := rfl
  zero := rfl
  passed := passed
  system := system
  order := by decide +kernel
  exp_mu := by decide +kernel
  exp_T := by decide +kernel
  row := passed_row
  list := fun k => List.all_eq_true.mp list k (List.mem_finRange k)
  rho := fun _ => rfl
  start := fun k => all_sound start (Nat.zero_le _) (by simp)
  value := value
  error := error_input
  bound := bound
  pow := pow
  eqs := by decide +kernel
  eq₀ := square
  eq₁ := logarithm

end QED.ChainPilot.Twin.Space.Start.NearData
end
