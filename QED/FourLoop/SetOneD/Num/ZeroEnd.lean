/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Ends
public import QED.FourLoop.SetOneD.Num.ZeroOne0
public import QED.FourLoop.SetOneD.Num.ZeroOne1
public import QED.FourLoop.SetOneD.Num.ZeroOne2
public import QED.FourLoop.SetOneD.Num.ZeroTwo0
public import QED.FourLoop.SetOneD.Num.ZeroTwo1
public import QED.FourLoop.SetOneD.Num.ZeroTwo2
public import QED.FourLoop.SetOneD.Num.ZeroNorm
public import QED.FourLoop.SetOneD.Num.ZeroLead
public import QED.FourLoop.SetOneD.Num.ZeroPow
public import QED.Quadrature.RegularEndInverse

/-!
# The end `y = 0`: all tests

The finite tests in the form in which the theorems use them, and the comparison of the data with the
system in `y`.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Num.Zero
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check
open QED.Quadrature.RegularEnd.Check.Data (Passed PassedLead)

theorem data_n : data.n = 30 := rfl

/-- All tests of the matrices. -/
theorem passed : Passed data where
  width := by decide +kernel
  one := fun i hi j hj => by
    have hi' : i < 30 := hi
    have hj' : j < 30 := hj
    rcases lt_or_ge i 10 with h | h
    · exact all_sound (all_sound one0 (Nat.zero_le _) (by simpa using h)) (Nat.zero_le _)
        (by simpa using hj')
    rcases lt_or_ge i 20 with h' | h'
    · exact all_sound (all_sound one1 h (by simpa using h')) (Nat.zero_le _) (by simpa using hj')
    · exact all_sound (all_sound one2 h' (by simpa using hi')) (Nat.zero_le _) (by simpa using hj')
  two := fun i hi j hj => by
    have hi' : i < 30 := hi
    have hj' : j < 30 := hj
    rcases lt_or_ge i 10 with h | h
    · exact all_sound (all_sound two0 (Nat.zero_le _) (by simpa using h)) (Nat.zero_le _)
        (by simpa using hj')
    rcases lt_or_ge i 20 with h' | h'
    · exact all_sound (all_sound two1 h (by simpa using h')) (Nat.zero_le _) (by simpa using hj')
    · exact all_sound (all_sound two2 h' (by simpa using hi')) (Nat.zero_le _) (by simpa using hj')
  three := fun i hi j hj =>
    all_sound (all_sound three (Nat.zero_le _) (by simpa [data_n] using hi)) (Nat.zero_le _)
      (by simpa [data_n] using hj)
  row := fun _ hi => all_sound matrix_rows (Nat.zero_le _) (by simpa [data_n] using hi)
  den := den
  nil := nil_

/-- All tests of the equations. -/
theorem passed_lead : PassedLead data leadData where
  pow := pow
  eq := fun _ ht => all_sound equations (Nat.zero_le _) (by simpa [data_n] using ht)
  inv := Data.inverse_of_table (e := 1186) (w := 2505) (E := table) (by norm_num)
    (fun _ ht => all_sound table_rows (Nat.zero_le _) (by simpa [data_n] using ht))
    fun _ hi => all_sound product (Nat.zero_le _) (by simpa [data_n] using hi)
  den := by decide +kernel

/-- The common factor of the data. -/
def common : List ℤ := [0x40000000000000000000000000000000000000,
  0x120000000000000000000000000000000000000]

/-- The data belong to the system in `y`. -/
theorem system : testEnd data 0 1 5 common = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Zero
end
