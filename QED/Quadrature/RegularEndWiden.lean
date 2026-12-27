/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.RegularEndData

/-!
# Storage of packed polynomials

The coefficients of the data at a regular singular end point become shorter with the order. They
are stored with one width for each order. The functions of this file turn the stored numbers into
packed polynomials with a constant width. They carry no statement: all tests are about their
output, so an error here can only make a test fail.
-/

@[expose] public section
namespace QED.Quadrature.RegularEnd.Check
open Residual

noncomputable section

/-- The number with the first `n` digits of `X`, where the digit of index `k` has the width given
by entry `k` of the list, brought to the width `a`. -/
def startWiden (a : ℕ) (l : List ℕ) (n X : ℕ) : ℕ :=
  List.rec (fun _ _ => 0) (fun m _ ih n X => Nat.rec 0 (fun n _ =>
    Nat.add (Nat.add (Nat.mod X (Nat.pow 2 m)) (Nat.sub (half a) (half m)))
      (Nat.shiftLeft (ih n (Nat.shiftRight X m)) a)) n) l n X

/-- A packed polynomial of width `a` from a number with decreasing widths. -/
def startUnpack (a : ℕ) (l : List ℕ) (n X : ℕ) : Code := ⟨n, startWiden a l n X⟩

/-- The coefficient of index `k` of the number `X` with digits of width `m` is multiplied by
`2 ^ (s (K - k))`; the result has the width `a`. -/
def startStretched (a m s : ℕ) (n X K : ℕ) : ℕ :=
  Nat.rec (fun _ _ => 0) (fun _ ih X K =>
    Nat.add (Nat.sub (Nat.add (Nat.shiftLeft (Nat.mod X (Nat.pow 2 m)) (Nat.mul s K)) (half a))
        (Nat.shiftLeft (half m) (Nat.mul s K)))
      (Nat.shiftLeft (ih (Nat.shiftRight X m) (Nat.sub K 1)) a)) n X K

/-- A polynomial in `b y`, `b = 2 ^ (-s)`, multiplied by `2 ^ (s K)`. -/
def startStretch (a m s K : ℕ) (n X : ℕ) : Code := ⟨n, startStretched a m s n X K⟩

end
end QED.Quadrature.RegularEnd.Check
end
