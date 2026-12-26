/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerMat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integer evaluator for three polynomial kernels and two triangles
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

/-- The normalized geometric kernel, before division by t^m. -/
def geo (a b t : ℤ) : ℕ → List ℤ
  | 0 => []
  | m+1 => plus [t^m] (times [a,b] (geo a b t m))

def reg (m : ℕ) := geo 5 (-2) 5 m
def smooth (m : ℕ) := geo 4 (-1) 8 m
def unit (m : ℕ) := geo 1 (-1) 2 m

def coeff (p : List ℤ) (j : ℕ) : ℤ := p[j]?.getD 0

def acc (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => acc f n + f n

def bin (j i : ℕ) : ℤ :=
  ((j.factorial / (i.factorial * (j-i).factorial) : ℕ) : ℤ)

def shift (p : Poly) (j : ℕ) := acc (fun i =>
  bin j i * (-1)^i * 2^(j-i) * H p i) (j+1)

structure Panels where
  low : Poly
  high : Poly

def Panels.fits (a : Panels) := Fits a.low ∧ Fits a.high

def big (a : Panels) (j : ℕ) := H a.low j + shift a.high j

def outside (a b : Panels) (j : ℕ) :=
  acc (fun i => bin j i * (big a i * big b (j-i) - H a.low i * H b.low (j-i))) (j+1)

def rect (a b : Panels) (p : List ℤ) :=
  acc (fun j => coeff p j * outside a b j) p.length

def productRow (a b : Panels) (p : List ℤ) :=
  acc (fun j => coeff p j * big a (j+1) * big b j) p.length

def diagTerm (a b : Poly) (p : List ℤ) (j : ℕ) :=
  (coeff b.p j * H a j + coeff b.q j * G a j)*w 0 j p -
    coeff b.q j * H a j * w 1 j p

def diag (a b : Poly) (p : List ℤ) :=
  acc (diagTerm a b p) 160

def mix (a b : Panels) (m : ℕ) :=
  rect a b (reg m) * (2*8^m) - productRow a b (smooth m)*5^m +
    (diag a.low b.low (unit m)+diag b.low a.low (unit m))*20^m

def scale (m : ℕ) : ℤ := 2*40^m * U^2

end
end QFT.Corner
end
