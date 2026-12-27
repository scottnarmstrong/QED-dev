/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndData
public meta import Lean.Elab.Term

/-!
# Storage of packed polynomials

The coefficients of the data at a regular singular end point become shorter with the order. The
source files store them with one width for each order. The two notations of this file give lists of
packed polynomials with a constant width, written as numerals. Nothing has to be trusted here: all
tests are about the resulting numerals, so an error in this file can only make a test fail.

Each number is written as `Nat.shiftRight x 64`, where the 64 lowest bits of the numeral `x` have no
meaning: Lean takes the hash value of a numeral from these bits, and without them nearly all
polynomials would have the same one, which makes the evaluation by the kernel slow.
-/

public meta section
namespace QED.Quadrature.RegularEnd.Check
open Lean Elab Term

/-- The number with `n` digits of width `a` from the number `x` whose digits have the widths given
by the list. The digits are coefficients with an offset of half the range. -/
def widen (a : Nat) : List Nat → Nat → Nat → Nat
  | m :: l, n + 1, x => (x % 2 ^ m + (2 ^ (a - 1) - 2 ^ (m - 1))) + widen a l n (x >>> m) <<< a
  | _, _, _ => 0

/-- The number with `n` digits of width `a` from the number `x` with digits of width `m`, where the
coefficient of index `i` is multiplied by `2 ^ (s (k - i))`. -/
def stretch (a m s : Nat) : Nat → Nat → Nat → Nat
  | n + 1, x, k => (((x % 2 ^ m) <<< (s * k) + 2 ^ (a - 1)) - 2 ^ (m - 1) <<< (s * k)) +
      stretch a m s n (x >>> m) (k - 1) <<< a
  | 0, _, _ => 0

/-- The number `x` with 64 additional low bits, which depend on all bits of `x`. -/
def salted (x : Nat) : Nat :=
  x <<< 64 + x % 18446744073709551557 * 11400714819323198485 % 2 ^ 64

/-- One stored polynomial: its number of coefficients and the number. -/
syntax packedItem := num num

/-- The list of packed polynomials with the given values. -/
def codes (f : Nat → Nat → Nat) (l : Array (TSyntax ``packedItem)) : TermElabM Expr := do
  let e ← l.toList.mapM fun i => match i with
    | `(packedItem| $n:num $x:num) => pure <| if n.getNat = 0 then Lean.mkConst ``Residual.nil else
        mkApp2 (Lean.mkConst ``Residual.Code.mk) (mkNatLit n.getNat)
          (mkApp2 (Lean.mkConst ``Nat.shiftRight) (mkNatLit (salted (f n.getNat x.getNat)))
            (mkNatLit 64))
    | _ => throwUnsupportedSyntax
  Meta.mkListLit (Lean.mkConst ``Residual.Code) e

/-- `packed% a [w₀, w₁, ...] [n x, ...]`: packed polynomials of the width `a`; the coefficients of
order `i` are stored with the width `wᵢ`. -/
elab "packed% " a:num " [" l:num,* "]" " [" x:packedItem,* "]" : term =>
  codes (widen a.getNat (l.getElems.toList.map (·.getNat))) x.getElems

/-- `stretched% a m s k [n x, ...]`: packed polynomials of the width `a` in the variable `2 ^ (-s) y`,
multiplied by `2 ^ (s k)`; the coefficients are stored with the width `m`. -/
elab "stretched% " a:num m:num s:num k:num " [" x:packedItem,* "]" : term =>
  codes (fun n x => stretch a.getNat m.getNat s.getNat n x k.getNat) x.getElems

end QED.Quadrature.RegularEnd.Check
end
