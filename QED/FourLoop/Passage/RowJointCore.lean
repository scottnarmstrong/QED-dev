/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLeg

/-!
# The test of a joint of two legs at a regular point: the program

At the point `X / Y` one leg ends and the next one begins. Every block of a leg has its end there,
at `z = 1` or `z = -1` in its own variable. So all square roots are `1`, the logarithms vanish, and
the rows on both sides are rational numbers. The test computes the difference of the two rows
exactly, in integers, and compares it with one stored bound for each function.

The value of a polynomial at `1` or `-1` is read off from its wide number: `2 ^ w` is `1` modulo
`2 ^ w - 1` and `-1` modulo `2 ^ w + 1`. So one remainder is enough for a polynomial.

* `jointTest`: the test. The bound of the function `j` is `h / 2 ^ P` with a stored number `h`.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open QED.Quadrature.ComplexPanel (bindN bindZ)

noncomputable section

/-- The kind of a block at a joint: a block of the leg on the left, with its end `z = 1`; one at
finite `x` on the right, with its end `z = -1`; a block of the last leg, with its end `z = 1`. -/
inductive Side where
  /-- on the left -/
  | left
  /-- on the right, at finite `x` -/
  | right
  /-- on the right, the last leg -/
  | far

/-- The value of the variable of the block at the joint. -/
def Side.z : Side → ℤ
  | .left => 1
  | .right => -1
  | .far => 1

/-- The number modulo which `2 ^ w` is this value. -/
def Side.modulus (w : ℕ) : Side → ℕ
  | .left => Nat.pred (Nat.pow 2 w)
  | .right => Nat.succ (Nat.pow 2 w)
  | .far => Nat.pred (Nat.pow 2 w)

/-- The sign of the block in the difference of the rows, with the factor `z ^ (-a)`. -/
def Side.pos (a : ℕ) : Side → Bool
  | .left => true
  | .right => Nat.beq (Nat.mod a 2) 1
  | .far => false

/-- The block belongs to the last leg. -/
def Side.isFar : Side → Bool
  | .left => false
  | .right => false
  | .far => true

/-- The end of the block is the point `X / Y`. -/
def Side.point (L : LegData) (X Y : ℕ) : Side → Bool
  | .left => Nat.beq (Nat.mul L.Q X) (Nat.mul (Nat.add L.C L.R) Y)
  | .right => Nat.beq (Nat.add (Nat.mul L.Q X) (Nat.mul L.R Y)) (Nat.mul L.C Y)
  | .far => Nat.beq (Nat.mul L.R X) (Nat.mul L.Q Y)

/-- The values of a block at the joint. -/
structure EndVal where
  /-- the sign -/
  pos : Bool
  /-- the block belongs to the last leg -/
  far : Bool
  /-- the factor -/
  f : ℕ
  /-- the value which stands for zero -/
  low : ℕ
  /-- the values of the polynomials, plus `low` -/
  V : ITree (Fn (List ℕ))

/-- The remainders of the numbers `u + K`, and the test of the digits of `u`. -/
def withRed (lim K q : ℕ) (us : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun c => c []) (fun u _ ih c =>
    and (Nat.beq (Nat.land u lim) u) (bindN (Nat.mod (Nat.add u K) q) fun x =>
      ih fun l => c (x :: l))) us

/-- The same for all functions, without the powers of the logarithm. -/
def withReds (lim K q : ℕ) (W : ITree (Fn (List (List ℕ)))) :
    (ITree (Fn (List ℕ)) → Bool) → Bool :=
  ITree.rec (motive := fun _ => (ITree (Fn (List ℕ)) → Bool) → Bool)
    (fun r c => withRed lim K q (at' [] r.u 0) fun l => c (.leaf ⟨r.a, r.q, r.k, r.o, l⟩))
    (fun m _ _ l r c => l fun a => r fun b => c (.node m a b)) W

/-- The conditions on the numbers of a block. -/
def endCond (P X Y : ℕ) (s : Side) (B : Block) : Bool :=
  and (and (and (Nat.ble B.L.v B.L.w) (Nat.ble 1 B.L.es.length))
    (and (Nat.blt 0 B.L.R) (Nat.blt 0 B.L.Q))) (and (Nat.ble B.P P) (s.point B.L X Y))

/-- The values of a block at the joint. -/
def withEnd (P X Y : ℕ) (s : Side) (B : Block) (c : EndVal → Bool) : Bool :=
  and (endCond P X Y s B) (withPieces B.L.w B.L.σ 0 0 fun ps low =>
    bindN (digSum B.L.w (fun _ => Nat.pred (Nat.pow 2 B.L.v)) B.L.M) fun lim =>
    bindN (s.modulus B.L.w) fun q => bindN (Nat.mul B.L.M (Nat.pow 2 B.L.v)) fun K =>
    and (and (Nat.beq (Nat.land low lim) low) (Nat.blt (Nat.mul 2 K) q))
      (withWide ps 1 B.L.U fun W => withReds lim K q W fun V =>
        bindN (Nat.mod (Nat.add low K) q) fun l => bindN (Nat.pow 2 (Nat.sub P B.P)) fun f =>
          c ⟨s.pos B.a, s.isFar, f, l, V⟩))

/-- The same for a list of blocks. -/
def withEnds (P X Y : ℕ) (es : List (Side × Block)) : (List EndVal → Bool) → Bool :=
  List.rec (motive := fun _ => (List EndVal → Bool) → Bool) (fun c => c [])
    (fun e _ ih c => withEnd P X Y e.1 e.2 fun g => ih fun l => c (g :: l)) es

/-- The factor of the values of a block for a function with the exponent `q`. -/
def EndVal.factor (X Y m : ℕ) (g : EndVal) (q : ℕ) : ℕ :=
  Bool.rec (Nat.mul g.f (Nat.pow X m))
    (Nat.mul g.f (Nat.mul (Nat.pow X (Nat.sub m q)) (Nat.pow Y q))) g.far

/-- The difference of the rows for the function `j` and the order `b`, as a difference of two
numbers which start with `p` and `n`. The numbers `Es` are the values of the leading
coefficients. -/
def jointSum (X Y m b : ℕ) (Es : List ℤ) (j : ℕ) (gs : List EndVal) :
    ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (fun p n c => c p n)
    (fun g _ ih p n c => Fn.rec (motive := fun _ => Bool) (fun _ q _ _ us =>
      and (Bool.rec true (Nat.ble q m) g.far)
        (conv (dropL b us) Es 0 0 0 0 fun p' n' s t => bindN (g.factor X Y m q) fun f =>
          bindN (Nat.mul f (Nat.add p' (Nat.mul g.low t))) fun x =>
          bindN (Nat.mul f (Nat.add n' (Nat.mul g.low s))) fun y =>
          Bool.rec (bindN (Nat.add p y) fun p => bindN (Nat.add n x) fun n => ih p n c)
            (bindN (Nat.add p x) fun p => bindN (Nat.add n y) fun n => ih p n c) g.pos))
      (g.V.get j)) gs

/-- The tests of all functions, the first being `j`. The pairs `hs` contain the highest order of a
function and its bound, `U` is the unit of the bounds. -/
def joints (K X Y m U : ℕ) (Ys : List ℕ) (gs : List EndVal) (cs : List ℕ) :
    List (ℕ × ℕ) → ℕ → Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → ℕ → Bool) (fun _ _ => true)
    (fun x _ ih hs j => List.rec (motive := fun _ => Bool) false (fun h hs' _ =>
      and (withPols K x fun e _ => evsK Ys e fun Es => bindN (Nat.mul h.2 U) fun H =>
        allBelow (fun b => jointSum X Y m b Es j gs 0 0 fun p n =>
          and (Nat.ble p (Nat.add n H)) (Nat.ble n (Nat.add p H))) (Nat.succ h.1))
        (bindN (Nat.succ j) fun j => ih hs' j)) hs) cs

/-- **The test of a joint** at the point `X / Y`, for the blocks `es` of both legs and the columns
`cols K cs` of the system. The number `D` bounds the degrees of the leading coefficients, `m` the
exponents of the multipliers on the last leg (`0` if the last leg does not occur). -/
def jointTest (K : ℕ) (cs : List ℕ) (D P X Y m : ℕ) (es : List (Side × Block))
    (hs : List (ℕ × ℕ)) : Bool :=
  and (and (Nat.blt 0 X) (Nat.blt 0 Y))
    (bindN (Nat.mul (Nat.pow Y D) (Nat.pow X m)) fun U =>
      withFun (fun k => Nat.mul (Nat.pow X k) (Nat.pow Y (Nat.sub D k))) (Nat.succ D) 0 fun Ys =>
        withEnds P X Y es fun gs => joints K X Y m U Ys gs cs hs 0)

/-- The sum of the bounds of the functions, times the bounds `β` of the solution, for all orders. -/
def jointErr (hs : List (ℕ × ℕ)) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0) (fun h _ ih β =>
    List.rec (motive := fun _ => ℕ) 0 (fun b β' _ =>
      Nat.add (Nat.mul (Nat.succ h.1) (Nat.mul h.2 b)) (ih β')) β) hs

end

end QED.FourLoop.Passage.Leg
