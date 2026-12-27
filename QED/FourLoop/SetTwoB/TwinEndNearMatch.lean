/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinEndNearRow
public import QED.FourLoop.SetTwoB.TwinSpacePathData
public import QED.Quadrature.RegularEndShift

/-!
# The end point `u = 1`: the data belong to the system

The system and the rows of the integrand in the data for the end point are the integer lists of
the system in `u = 1 - y / 64`, up to a common constant and a common factor of numerators and
denominator, `8192 + 1600 y + 150 y ^ 2` for the system and `8192 + 1472 y + 138 y ^ 2` for the
rows. The rows contain the Taylor polynomial of `-log (1 - y / 64)` of degree 61; `tail_test` bounds
the influence of the rest. Evaluated by the kernel.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.EndNear
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check
open Space.Path (pathDen pathNum readDen readNum)

/-- The entry of a matrix of lists of integers. -/
def entryAt (G : List (List (List ℤ))) (i j : ℕ) : List ℤ := (G.getD i []).getD j []

/-- The least common multiple of the numbers from 1 to 61. -/
def common : ℕ := 591133442051411133755680800

/-- The constant of the denominator of the rows. -/
def denConst : ℕ := 2 ^ 413 *
  0x517ee559d0bec99ea1a6b

/-- The constant of the numerators of the rows. -/
def numConst : ℕ := 7967689967141984879325505009971489669120

/-- The denominator of the system. -/
theorem den_match :
    agreeMoved 320 217 1 1 64 (-1) 64 31 [8192, 1600, 150] data.D pathDen 7 = true := by
  decide +kernel

/-- The numerators of the system. -/
theorem num_match : Data.block (fun i j => agreeMoved 320 217 64 1 64 (-1) 64 31
    [-8192, -1600, -150] (nth nil (nth [] data.N j) i) (entryAt pathNum i j) 0) 0 54 0 54 =
      true := by decide +kernel

/-- The denominator of the integrand. -/
theorem read_den_match : agreeMoved 800 781 1 denConst 64 (-1) 64 30 [8192, 1472, 138] rowData.D
    readDen 8 = true := by decide +kernel

/-- The rows of the integrand. -/
theorem read_match : all (fun i => agreePair 900 781 1 numConst (common * 64 ^ 61) 64 (-1) 64 30
    [8192, 1472, 138] (logList common 64 61) (nth nil (nth [] rowData.R 0) i)
    (entryAt readNum i 0) (entryAt readNum i 1)) 0 54 = true := by decide +kernel

/-- The rest of the Taylor series: a rough bound, which is enough. -/
theorem tail_test : Nat.ble
    (denConst * 9802 * natSum (fun i => Nat.mul (norm1 (entryAt readNum i 1)) (data.vn i)) 54)
    (63 * 2 ^ 234 * (rowData.d - bound rowData.nD rowData.eD) * 2 ^ 17) = true := by
  decide +kernel

end QED.ChainPilot.Twin.Space.EndNear
end
