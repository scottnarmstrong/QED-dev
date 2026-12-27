/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalLane
public import QED.FourLoop.SetFourA.Num.NodeParts
public import QED.FourLoop.SetFourA.Num.NodeTableData

/-!
# The table of a shape in packed form

The `150` polynomials of the table are evaluated together, as the digits of one number in base
`2 ^ W`. The part which depends only on `r` is computed once for a row of shapes (`layers`); a shape
costs one multiplication for each power of `h` and each sign. Then the positive and the negative
values are separated (`above`), multiplied by the factors of the rows and columns, and cut to `P`
binary places (`rowsOf`).
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeTable
open Eval NodeSpan NodeParts

/-- The number with `n` digits `1` in base `2 ^ W`. -/
def ones (W n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)

/-- The powers `r ^ 0, …, r ^ (n - 1)`, rounded down, as digits in base `2 ^ (D + 1)`. -/
def powerDigits (D r : ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ ih q => Nat.add q (Nat.shiftLeft (force (mulDown D q r) ih)
    (Nat.add D 1))) n

/-- The value of a list of terms, from the powers of `r`. By the recursor of the pair the kernel
finds each power of `r` once. -/
def termSum (D R : ℕ) : List (ℕ × ℕ) → ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ) 0 fun t _ s =>
    @Prod.rec ℕ ℕ (fun _ => ℕ) (fun a c => Nat.add (Nat.mul c (lane (Nat.add D 1) R a)) s) t

/-- The values of one sign for all places of the table, packed. -/
def layerPart (D W R : ℕ) (f : Split → List (ℕ × ℕ)) : List Split → ℕ :=
  @List.rec Split (fun _ => ℕ) 0 fun s _ r => Nat.add (termSum D R (f s)) (Nat.shiftLeft r W)

/-- The packed coefficients of one power of `h`. -/
structure Layer where
  pos : ℕ
  neg : ℕ

/-- The coefficients of all powers of `h`, for one `r`. -/
def layers (D W R : ℕ) : List (List Split) → (List Layer → ℕ) → ℕ :=
  @List.rec (List Split) (fun _ => (List Layer → ℕ) → ℕ) (fun k => k []) fun c _ ih k =>
    force (layerPart D W R (fun s => s.1) c) fun p =>
      force (layerPart D W R (fun s => s.2) c) fun n => ih fun l => k (⟨p, n⟩ :: l)

/-- The sum over the powers `H, H h, …`: the two signs and the common error of all digits, with
`2 D` binary places. -/
def layerSum (D : ℕ) (h : Span) (k : ℕ → ℕ → ℕ → ℕ) : List Layer → Span → ℕ → ℕ → ℕ → ℕ :=
  @List.rec Layer (fun _ => Span → ℕ → ℕ → ℕ → ℕ) (fun _ p n e => k p n e) fun L _ ih H p n e =>
    force (Nat.add p (Nat.mul H.lo L.pos)) fun p => force (Nat.add n (Nat.mul H.lo L.neg)) fun n =>
      force (Nat.add e (Nat.add (Nat.shiftLeft (Nat.sub H.hi H.lo) (Nat.add D 21))
        (Nat.shiftLeft H.hi 26))) fun e => bind (H.mul D h) fun H => ih H p n e

/-- The digits `2 ^ B + v` with `v ≥ 0` are replaced by `v`, the digits `2 ^ B - v` by `0`. -/
def above (B I x : ℕ) : ℕ :=
  force (Nat.land (Nat.shiftRight x B) I) fun b => Nat.land x (Nat.sub (Nat.shiftLeft b B) b)

/-- The five columns of a row, from the place `s` on, multiplied by their factors. -/
def rowDigits (G X : ℕ) (g : Span → ℕ) : List Span → ℕ → ℕ → ℕ :=
  @List.rec Span (fun _ => ℕ → ℕ → ℕ) (fun _ a => a) fun K _ ih s a =>
    force (Nat.add (Nat.shiftLeft a G)
      (Nat.mul (Nat.mod (Nat.shiftRight X s) (Nat.pow 2 G)) (g K))) fun a => ih (Nat.sub s G) a

/-- The numbers which are the same for all rows of a shape. -/
structure Cut where
  /-- The number of binary places which are dropped. -/
  drop : ℕ
  /-- The digits which remain. -/
  keep : ℕ
  /-- The digits which have to be zero. -/
  zero : ℕ
  /-- The digits `1`. -/
  one : ℕ

/-- The digits of a row, cut to `P` places; it fails if a digit is too large. -/
def cutRow (c : Cut) (e a : ℕ) (k : ℕ → ℕ) : ℕ :=
  force (Nat.land (Nat.shiftRight a c.drop) c.keep) fun a =>
    guard (Nat.beq (Nat.land a c.zero) 0) (force (Nat.add a (Nat.mul e c.one)) k)

/-- The rows of the table: the positive coefficients are between the packed numbers `X` and `Y`, the
negative ones between `X'` and `Y'`. Both signs are put into one number with `50` digits. -/
def rowsOf (W : ℕ) (c : Cut) (X Y X' Y' : ℕ) :
    List (List Span) → ℕ → (List Row → ℕ) → ℕ :=
  @List.rec (List Span) (fun _ => ℕ → (List Row → ℕ) → ℕ) (fun _ k => k []) fun K _ ih s k =>
    force (Nat.mul 5 W) fun G => force (Nat.mul 25 W) fun T =>
      cutRow c 0 (rowDigits G X Span.lo K s 0) fun a => cutRow c 1 (rowDigits G Y Span.hi K s 0)
        fun b => cutRow c 0 (rowDigits G X' Span.lo K s 0) fun a' =>
          cutRow c 1 (rowDigits G Y' Span.hi K s 0) fun b' =>
            force (Nat.add a (Nat.shiftLeft a' T)) fun l =>
              force (Nat.add b (Nat.shiftLeft b' T)) fun u =>
                ih (Nat.sub s T) fun m => k (⟨l, u⟩ :: m)

/-- The conditions for the numbers `P`, `D`, `B`, `W`. -/
def sizesOk (P D B W : ℕ) : Bool :=
  and (Nat.ble (Nat.add (Nat.mul 2 D) 41) B) (and (Nat.ble (Nat.add B 1) W)
    (and (Nat.ble P (Nat.mul 3 D)) (Nat.ble (Nat.add (Nat.mul 3 D) 1) W)))

/-- The masks for all rows. -/
def cutOf (P D W : ℕ) (k : Cut → ℕ) : ℕ :=
  force (Nat.sub (Nat.mul 3 D) P) fun d => force (ones W 25) fun J =>
  force (Nat.mul J (Nat.sub (Nat.pow 2 (Nat.sub W d)) 1)) fun M =>
  force (Nat.mul J (Nat.sub (Nat.pow 2 (Nat.sub W d)) (Nat.pow 2 (Nat.add P 1)))) fun Z =>
    k ⟨d, M, Z, J⟩

/-- **The rows of the table**, from the coefficients for one `r`, from `h`, and from the factors
of the rows and columns. The numbers `D`, `B`, `W` are the precision, the size of a digit before
the multiplication by the factors, and the length of a digit. -/
def tableRows (P D B W : ℕ) (L : List Layer) (h : Span) (K : List (List Span))
    (k : List Row → ℕ) : ℕ :=
  guard (sizesOk P D B W) <| layerSum D h (fun p n e =>
    guard (Nat.blt e (Nat.pow 2 (Nat.sub B 1))) <|
    force (ones W 150) fun I => force (Nat.shiftLeft I B) fun O => force (Nat.mul I e) fun E =>
    force (Nat.sub (Nat.add p O) (Nat.add n E)) fun x =>
    force (Nat.sub (Nat.add (Nat.add p O) E) n) fun y =>
    force (Nat.shiftLeft O 1) fun O₂ =>
    force (above B I x) fun a => force (above B I y) fun b =>
    force (above B I (Nat.sub O₂ y)) fun a' => force (above B I (Nat.sub O₂ x)) fun b' =>
    cutOf P D W fun c => rowsOf W c a b a' b' K (Nat.mul 145 W) k)
    L (Span.one D) 0 0 0

end QED.FourLoop.SetFourA.Num.NodeTable
end
