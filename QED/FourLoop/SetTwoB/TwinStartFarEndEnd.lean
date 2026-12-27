/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwoB.TwinStartFarEndOne
public import QED.FourLoop.SetTwoB.TwinStartFarEndTwo
public import QED.FourLoop.SetTwoB.TwinStartFarEndFour
public import QED.FourLoop.SetTwoB.TwinStartFarEndValue0
public import QED.FourLoop.SetTwoB.TwinStartFarEndValue1
public import QED.FourLoop.SetTwoB.TwinStartFarEndError0
public import QED.FourLoop.SetTwoB.TwinStartFarEndError1
public import QED.FourLoop.SetTwoB.TwinStartFarEndSystem
public import QED.FourLoop.SetTwoB.TwinStartFarEndLead

/-!
# The end t = infinity of the integration in t: all tests

The finite tests in the form which `start_values` uses.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.Start.FarData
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

/-- All tests of the leading terms. -/
theorem passed_lead : PassedLead data leadData where
  pow := pow
  eq := fun _ hi => all_sound equations (Nat.zero_le _) (by simpa [data_n] using hi)
  inv := fun _ hi => all_sound inverse (Nat.zero_le _) (by simpa [data_n] using hi)
  den := by decide +kernel

/-- **The end at infinity**: all finite tests and inequalities. -/
theorem far : FarEnd Log.sharp data startData leadData row result size coordError input error where
  number := rfl
  one := rfl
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
  lead := passed_lead
  range := by decide +kernel
  exp_eq := by decide +kernel
  size := by decide +kernel
  size_nonneg := by decide +kernel
  small := by decide +kernel
  near := by decide +kernel
  vector := by decide +kernel

end QED.ChainPilot.Twin.Space.Start.FarData
end
