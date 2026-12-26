/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerHankel
public import QED.FourLoop.Quadrature.CornerFast
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reuse complete moment rows in the two-dimensional rational quadrature
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

namespace Table

def atIndex (k j : ℕ) (p : List ℤ) : ℤ :=
  if j < 320 ∧ j+p.length ≤ 320 then index M 320 k p j else w k j p

theorem atIndex_eq (k j : ℕ) (p : List ℤ) : atIndex k j p = w k j p := by
  rw [atIndex]
  split
  · next h => exact index_eq h.1 h.2
  · rfl

def rowH (p : Poly) (j : ℕ) := atIndex 0 j p.p - atIndex 1 j p.q
def rowG (p : Poly) (j : ℕ) := 2*atIndex 2 j p.q - atIndex 1 j p.p
def rowBig (p : Panels) (j : ℕ) := rowH p.low j + acc (fun i =>
    bin j i * (-1)^i * 2^(j-i) * rowH p.high i) (j+1)
def pair (a b : Panels) (j : ℕ) :=
  acc (fun i => bin j i * (fetch (rowBig a) i * fetch (rowBig b) (j-i) -
    fetch (rowH a.low) i * fetch (rowH b.low) (j-i))) (j+1)
def tr (a b : Poly) (p : List ℤ) :=
  acc (fun j => (coeff b.p j*rowH a j + coeff b.q j*rowG a j)*atIndex 0 j p -
    coeff b.q j*rowH a j*atIndex 1 j p) 160

def total (a b : Panels) (m : ℕ) :=
  acc (fun j => coeff (reg m) j * pair a b j) (reg m).length * (2*8^m) -
    acc (fun j => coeff (smooth m) j * fetch (rowBig a) (j+1) * fetch (rowBig b) j)
      (smooth m).length * 5^m +
    (tr a.low b.low (unit m)+tr b.low a.low (unit m))*20^m

theorem total_eq (a b : Panels) (m : ℕ) : total a b m = mix a b m := by
  simp only [total,mix,tr,fetch_eq,pair,rowBig,rowH,rowG,atIndex_eq,
    rect,productRow,outside,big,shift,diag,H]
  rfl

end Table

end
end QFT.Corner
end
