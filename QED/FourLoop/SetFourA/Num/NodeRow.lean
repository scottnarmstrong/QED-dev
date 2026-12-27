/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeExp
public import QED.FourLoop.SetFourA.Num.NodeTotal
public import QED.FourLoop.SetFourA.Num.NodeValue

/-!
# The test of one row of the grid

A row consists of the shapes with the same ratio `r` in one piece of the grid. `rowTest` computes
the ratio, the scales, the nodes in `y` and all weights from the data of the rules, and compares the
sum over neighbouring shapes of the row with two given numbers. The other arguments (precision,
sizes of digits, exponents of the factors) decide only whether the test succeeds.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeRow
open Eval NodeSpan NodeParts NodeRule NodePiece NodeGrid NodeChunk

/-- The formats of a row. -/
structure Format where
  /-- The places of the shape and of the table. -/
  shape : ℕ
  /-- The digits of the table before the factors. -/
  small : ℕ
  /-- The digits of the table. -/
  large : ℕ
  /-- The additional places of the ratio. -/
  ratio : ℕ
  /-- The additional places of the scales. -/
  scale : ℕ
  /-- The number of squarings in the exponential function. -/
  squarings : ℕ
  /-- The number of terms of the exponential series. -/
  terms : ℕ
  /-- The places of the result. -/
  places : ℕ
  /-- The number which is added to each term. -/
  offset : ℕ
  /-- The digits of the result. -/
  digits : ℕ

/-! ### Nodes and weights -/

/-- The node with the index `i` of a rule with `b` places: hands over `s` and `w`, where the node is
`s / 2 ^ b - 1` and the weight `w / 2 ^ b`. -/
def pick (b : ℕ) : List Pair → ℕ → (ℕ → ℕ → ℕ) → ℕ :=
  @List.rec Pair (fun _ => ℕ → (ℕ → ℕ → ℕ) → ℕ) (fun _ _ => 0) fun p _ ih i k =>
    bif Nat.beq p.node 0 then
      bif Nat.beq i 0 then k (Nat.pow 2 b) (Nat.mul 2 p.weight)
      else force (Nat.sub i 1) fun i => ih i k
    else bif Nat.beq i 0 then guard (Nat.blt p.node (Nat.pow 2 b)) <|
      k (Nat.add (Nat.pow 2 b) p.node) p.weight
    else bif Nat.beq i 1 then guard (Nat.blt p.node (Nat.pow 2 b)) <|
      k (Nat.sub (Nat.pow 2 b) p.node) p.weight
    else force (Nat.sub i 2) fun i => ih i k

/-- The pair with the index `i`. -/
def pickPair : List Pair → ℕ → (ℕ → ℕ → ℕ) → ℕ :=
  @List.rec Pair (fun _ => ℕ → (ℕ → ℕ → ℕ) → ℕ) (fun _ _ => 0) fun p _ ih i k =>
    bif Nat.beq i 0 then k p.node p.weight else force (Nat.sub i 1) fun i => ih i k

/-- The enclosure multiplied by `a / b`. -/
def times (s : Span) (a b : ℕ) : Span :=
  ⟨Nat.div (Nat.mul s.lo a) b, Nat.add (Nat.div (Nat.mul s.hi a) b) 1⟩

/-- The ratio with the index `i` of a cell, with `X` places: hands over `r`, and `e`, `a`, `b` such
that the weight is `e a / b`. For the cut zero `e` is exactly one. -/
def ratioAt (F : ℕ → Rule) (X m N : ℕ) (c : Cell) (i : ℕ) (k : Span → Span → ℕ → ℕ → ℕ) : ℕ :=
  force (F c.ratioOrder).bits fun b => pick b (F c.ratioOrder).pairs i fun s w =>
  force s fun s => force w fun w => force (Nat.pow 2 (Nat.add b 1)) fun q =>
  bif c.long then guard (Nat.ble 1 c.cut) <|
    expNeg X m N (Nat.mul c.cut s) q fun e => k e e (Nat.mul c.cut w) q
  else (bif Nat.beq c.cut 0 then bind (Span.one X) else expNeg X m N c.cut 1) fun e =>
    bind (times e s q) fun r => k r e w q

/-- The node in `y` with the index `i`: hands over `a, b, w, q`, where the node is `a / b` and the
weight `w / q`. -/
def angleAt (F : ℕ → Rule) (n : ℕ) (P : Panel) (i : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  match P with
  | .full => force (Nat.pow 2 (F (Nat.mul 2 n)).bits) fun q =>
      pickPair (F (Nat.mul 2 n)).pairs i fun v w => k v q w q
  | .step p => force (F n).bits fun b => force (Nat.mul (Nat.pow 5 (Nat.add p 1)) (Nat.pow 2 b))
      fun q => pick b (F n).pairs i fun s w =>
        k (Nat.add (Nat.pow 2 b) (Nat.mul 2 s)) q (Nat.mul 2 w) q
  | .last p => force (F n).bits fun b => force (Nat.mul (Nat.mul 2 (Nat.pow 5 p)) (Nat.pow 2 b))
      fun q => pick b (F n).pairs i fun s w => k s q w q

/-! ### The scales -/

/-- The scale `x = k a / b`, for `k ≥ 0`. -/
def upperScale (X m N a b k : ℕ) (f : Scale → ℕ) : ℕ :=
  force (Nat.mul 2 (Nat.mul k a)) fun t => expNeg X m N t b fun e =>
    force (Nat.div (Nat.mul t (Nat.pow 2 X)) b) fun u =>
      bind (Span.one X) fun o => f ⟨true, e, o, ⟨u, Nat.add u 1⟩⟩

/-- The scale `x = -k a / b`, for `k ≥ 0`. -/
def lowerScale (X m N a b k : ℕ) (f : Scale → ℕ) : ℕ :=
  force (Nat.mul k a) fun t => expNeg X m N t b fun e =>
    bind (e.mul X e) fun s => f ⟨false, s, e, ⟨0, 0⟩⟩

/-- The scales `(u - v + i) a / b` for `n` neighbouring numbers `i`. -/
def scaleList (X m N a b u v : ℕ) (n : ℕ) : ℕ → (List Scale → ℕ) → ℕ :=
  Nat.rec (fun _ f => f []) (fun _ ih i f =>
    (bif Nat.ble v (Nat.add u i) then upperScale X m N a b (Nat.sub (Nat.add u i) v)
      else lowerScale X m N a b (Nat.sub v (Nat.add u i))) fun S =>
        force (Nat.add i 1) fun i => ih i fun l => f (S :: l)) n

/-! ### The row -/

/-- `1 / (48 π)` with `X` places. -/
def inversePi (T : Table) (X : ℕ) (k : Span → ℕ) : ℕ :=
  guard (Nat.blt 4096 T.halfPi) <| force (Nat.pow 2 (Nat.add X (Nat.add T.bits 24))) fun p =>
    bind ⟨Nat.div p (Nat.mul 96 (Nat.add T.halfPi 4096)),
      Nat.add (Nat.div p (Nat.mul 96 (Nat.sub T.halfPi 4096))) 1⟩ k

/-- The contribution of the shape with the index `j` in the row. The numbers `n` and `z` are read
from `hints`, which has two digits of 10 bits for each shape. -/
def shapeAt (F : ℕ → Rule) (C : Constants) (E : Format) (c : Cell) (hints : ℕ)
    (L : List NodeTable.Layer) (l : List Scale) (r e : Span) (g q : ℕ) (j : ℕ) : ℕ :=
  angleAt F c.order c.panel j fun a b w q' =>
  force a fun a => force w fun w => guard (and (Nat.ble 1 a) (Nat.blt a b)) <|
  force (lane 10 hints (Nat.mul 2 j)) fun n =>
  force (lane 10 hints (Nat.add (Nat.mul 2 j) 1)) fun z =>
  force (Nat.div (Nat.mul a (Nat.pow 2 E.shape)) b) fun y =>
  bind ((times e (Nat.mul (Nat.mul g w) (Nat.mul (Nat.mul 2 a) (Nat.pow 2 (Nat.add n z))))
    (Nat.mul (Nat.mul q q') b)).drop (Nat.sub (Nat.add E.shape E.ratio) C.bits)) fun γ =>
  NodeValue.shapeValue C E.shape E.small E.large n z E.places E.offset E.digits E.scale L l r
    ⟨y, Nat.add y 1⟩ γ

/-- **The test of a row**: the shapes `j ≤ t < j + m` in the row `i` of the piece `p`, where the
step of the grid is `a / b`. -/
def rowTest (F : ℕ → Rule) (a b : ℕ) (C : Constants) (E : Format) (p : Piece Cell)
    (i j m hints lo hi : ℕ) : ℕ :=
  guard (and (Nat.ble 1 b) (and (Nat.ble C.bits E.shape)
    (Nat.ble (Nat.add j m) (angleCount F p.cell.order p.cell.panel)))) <|
  force (Nat.add E.shape E.ratio) fun X =>
  ratioAt F X E.squarings E.terms p.cell i fun r e g q => force g fun g =>
  force (Nat.shiftRight r.lo E.ratio) fun r₀ =>
  guard (Nat.ble r.hi (Nat.mul (Nat.add r₀ 1) (Nat.pow 2 E.ratio))) <|
  inversePi C.table X fun π => bind (e.mul X π) fun e =>
  force p.first.toNat fun u => force (Int.neg p.first).toNat fun v =>
  scaleList (Nat.add C.bits E.scale) E.squarings E.terms a b u v p.count 0 fun l =>
  force (NodeTable.powerDigits E.shape r₀ 17 (Nat.pow 2 E.shape)) fun R =>
  NodeTable.layers E.shape E.large R NodeTable.coefficients fun L =>
  bif chunk E.digits (shapeAt F C E p.cell hints L l ⟨r₀, Nat.add r₀ 1⟩ e g q) j m lo hi then 1
    else 0

end QED.FourLoop.SetFourA.Num.NodeRow
end
