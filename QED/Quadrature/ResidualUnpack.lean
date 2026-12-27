/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.ResidualCheck

/-!
# Storage of packed polynomials with one width per order

The coefficients of a Taylor polynomial become shorter with the order. They are stored with one
width for each order, and `unpack` turns the stored number into a packed polynomial of constant
width. The functions carry no statement: the finite tests are about their output, so an error here
can only make a test fail.
-/

@[expose] public section
namespace QED.Quadrature.Residual.Stored

noncomputable section

/-- The number with the first `n` digits of `X`, where the digit of index `k` has the width given
by entry `k` of the list, brought to the width `a`. -/
def widen (a : ℕ) (l : List ℕ) (n X : ℕ) : ℕ :=
  List.rec (fun _ _ => 0) (fun m _ ih n X => Nat.rec 0 (fun n _ =>
    Nat.add (Nat.add (Nat.mod X (Nat.pow 2 m)) (Nat.sub (half a) (half m)))
      (Nat.shiftLeft (ih n (Nat.shiftRight X m)) a)) n) l n X

/-- A packed polynomial of width `a` from a number with the widths `l`. -/
def unpack (a : ℕ) (l : List ℕ) (n X : ℕ) : Code := ⟨n, widen a l n X⟩

end
end QED.Quadrature.Residual.Stored
end
