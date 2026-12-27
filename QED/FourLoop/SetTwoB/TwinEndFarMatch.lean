/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinEndFarRowLow
public import QED.FourLoop.SetTwoB.TwinSpacePathData
public import QED.Quadrature.RegularEndMatch

/-!
# The end point at infinity: the data belong to the system

The system and the rows of the integrand in the data for the end point are, up to common powers of
two, the integer lists of the system in `u`, with `y = 1024 u`. Evaluated by the kernel.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.EndFar
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check
open Space.Path (pathDen pathNum readDen readNum)

/-- The entry of a matrix of lists of integers. -/
def entryAt (G : List (List (List ℤ))) (i j : ℕ) : List ℤ := (G.getD i []).getD j []

/-- The denominator of the system. -/
theorem den_match : agree 316 1 (2 ^ 270) 10 data.D pathDen 4 = true := by decide +kernel

/-- The numerators of the system. -/
theorem num_match : Data.block (fun i j => agree 316 1 (2 ^ 300) 10 (nth nil (nth [] data.N j) i)
    (entryAt pathNum i j) 0) 0 54 0 54 = true := by decide +kernel

/-- The denominator of the integrand. -/
theorem read_den_match : agree 393 1 (2 ^ 290) 10 rowLow.D readDen 5 = true := by decide +kernel

/-- The integrand without logarithms. -/
theorem read_zero : all (fun i => agree 393 1 (rowLow.sig * 2 ^ 290) 10
    (nth nil (nth [] rowLow.R 0) i) (entryAt readNum i 0) 0) 0 54 = true := by decide +kernel

/-- The factor of `log y`. -/
theorem read_one : all (fun i => agree 393 1 (rowLow.sig * 2 ^ 290) 10
    (nth nil (nth [] rowLow.R 1) i) ((entryAt readNum i 1).map Int.neg) 0) 0 54 = true := by
  decide +kernel

/-- The factor of `log 2`. -/
theorem read_two : all (fun i => agree 393 1 (10 * (rowLow.sig * 2 ^ 290)) 10
    (nth nil (nth [] rowLow.R 2) i) (entryAt readNum i 1) 0) 0 54 = true := by decide +kernel

/-- There is no term with `log 2 * log y`. -/
theorem read_three : all (fun i => Nat.beq (nth nil (nth [] rowLow.R 3) i).len 0) 0 54 = true := by
  decide +kernel

end QED.ChainPilot.Twin.Space.EndFar
end
