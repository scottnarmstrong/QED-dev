/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeDilog
public import QED.FourLoop.SetFourA.Num.NodeTable

/-!
# The numbers of one shape

`shapeParts` computes from enclosures of `r` and `y` all numbers which the evaluation at a node
needs and which do not depend on the scale: the packed table, the three angles, the three ratios,
`(1 + r w) ^ 2` and `δ`. The shape is computed with `D` binary places, the result has `P`.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeShape
open Eval NodeSpan NodeParts NodeTable NodeDilog

/-- The numbers of one shape. -/
structure Shape where
  /-- The rows of the table, both signs. -/
  rows : List Row
  a₀ : Angle
  a₁ : Angle
  a₂ : Angle
  /-- `r`. -/
  d₀ : Span
  /-- `1`. -/
  d₁ : Span
  /-- `1 + r w`. -/
  d₂ : Span
  /-- `(1 + r w) ^ 2`. -/
  square : Span
  /-- `δ`. -/
  area : Span

/-- An angle from its sine, the absolute value of its cosine and the factor `ratio`. -/
def angleOf (C : Constants) (obtuse : Bool) (s c q : Span) (k : Angle → ℕ) : ℕ :=
  arctangent C.table s c fun β => bind (β.times 2) fun θ =>
  bind ((s.mul C.bits c).times 2) fun sn => bind (c.mul C.bits c) fun c₂ =>
  bind (s.mul C.bits s) fun s₂ =>
  bif Nat.ble s₂.hi c₂.lo then bind (c₂.sub s₂) fun cs =>
    dilogSpan C (Span.one C.bits) ⟨0, 0⟩ θ sn cs false fun g =>
      k ⟨obtuse, s, c, θ, sn, false, cs, q, g⟩
  else guard (Nat.ble c₂.hi s₂.lo) <| bind (s₂.sub c₂) fun cs =>
    dilogSpan C (Span.one C.bits) ⟨0, 0⟩ θ sn cs true fun g =>
      k ⟨obtuse, s, c, θ, sn, true, cs, q, g⟩

/-- The numbers with `D` binary places from which everything else is computed. -/
structure Base where
  r : Span
  /-- `1 + r w`. -/
  c : Span
  /-- `w (2 + r w)`. -/
  h : Span
  /-- `δ`. -/
  area : Span
  /-- `√δ`. -/
  root : Span
  /-- `1 / r`. -/
  ir : Span
  /-- `1 / (1 + r w)`. -/
  ic : Span
  /-- `1 / √δ`. -/
  ig : Span

/-- The basic numbers of the shape with `w = 1 - y ^ 2`. -/
def baseOf (D : ℕ) (r y : Span) (k : Base → ℕ) : ℕ :=
  bind (y.mul D y) fun m => bind ((Span.one D).sub m) fun w =>
  bind ((Span.one D).add (r.mul D w)) fun c => bind ((Span.one D).add c) fun e =>
  bind (w.mul D e) fun h =>
  bind ((((Span.one D).times 2).sub m).mul D ((e.mul D e).sub (r.mul D r))) fun f =>
  bind (f.root D) fun g₁ => bind (y.mul D g₁) fun g => bind (m.mul D f) fun δ =>
  quotient D (Span.one D) r fun ir => quotient D (Span.one D) c fun ic =>
  quotient D (Span.one D) g fun ig => k ⟨r, c, h, δ, g, ir, ic, ig⟩

/-- The factors of the columns. -/
def columnSpans (D : ℕ) (b : Base) (k : List Span → ℕ) : ℕ :=
  bind (b.ir.mul D b.ir) fun ir₂ => bind (b.ic.mul D b.ic) fun ic₂ =>
  bind ((b.ir.mul D b.ig).times 2) fun b₀ => bind (ir₂.mul D ir₂) fun b₁ =>
  bind (ic₂.mul D ic₂) fun b₃ => bind (ir₂.mul D ic₂) fun b₄ => k [b₀, b₁, Span.one D, b₃, b₄]

/-- The factors of the rows, multiplied by `1 / (r (1 + r w) δ √δ)`. -/
def rowSpans (D : ℕ) (b : Base) (k : List Span → ℕ) : ℕ :=
  bind (b.ir.mul D b.ir) fun ir₂ => bind (b.ic.mul D b.ic) fun ic₂ =>
  bind ((b.ir.mul D b.ic).mul D ((b.ig.mul D b.ig).mul D b.ig)) fun a =>
  bind (a.mul D ir₂) fun a₀ => bind (a.mul D ic₂) fun a₂ => bind (a₀.mul D ic₂) fun a₄ =>
    k [a₀, a, a₂, a₂, a₄, a₀]

/-- One row factor times all column factors, divided by `2 ^ n`. All numbers must be below
`2 ^ z`. -/
def rowFactors (D n z : ℕ) (a : Span) : List Span → (List Span → ℕ) → ℕ :=
  @List.rec Span (fun _ => (List Span → ℕ) → ℕ) (fun k => k []) fun b _ ih k =>
    bind ((a.mul D b).drop n) fun q => guard (Nat.blt q.hi (Nat.pow 2 z)) <|
      ih fun l => k (q :: l)

/-- The factors of the table: all products of a row factor and a column factor, divided by
`2 ^ n`. -/
def factors (D n z : ℕ) (cols : List Span) : List Span → (List (List Span) → ℕ) → ℕ :=
  @List.rec Span (fun _ => (List (List Span) → ℕ) → ℕ) (fun k => k []) fun a _ ih k =>
    rowFactors D n z a cols fun l => ih fun m => k (l :: m)

/-- The angle opposite to the side `r`. -/
def angleZero (C : Constants) (D : ℕ) (b : Base) (k : Angle → ℕ) : ℕ :=
  force (Nat.sub D C.bits) fun d => bind (b.c.mul D b.c) fun c₂ =>
  bind ((((b.root.mul D b.ic).mul D b.r).part 2).drop d) fun s =>
  bind (((((Span.one D).add c₂).sub (b.r.mul D b.r)).mul D b.ic |>.part 2).drop d) fun c =>
  bind ((((c₂.mul D b.ir).mul D b.ig).times 2).drop d) fun q => angleOf C false s c q k

/-- The angle opposite to the side `1`. -/
def angleOne (C : Constants) (D : ℕ) (b : Base) (k : Angle → ℕ) : ℕ :=
  force (Nat.sub D C.bits) fun d => bind (b.c.mul D b.c) fun c₂ =>
  bind (((b.root.mul D b.ic).part 2).drop d) fun s =>
  bind ((((b.r.add b.h).mul D b.ic).part 2).drop d) fun c =>
  bind ((((c₂.mul D b.r).mul D b.ig).times 2).drop d) fun q => angleOf C false s c q k

/-- The angle opposite to the side `1 + r w`; it can be obtuse. -/
def angleTwo (C : Constants) (D : ℕ) (b : Base) (k : Angle → ℕ) : ℕ :=
  force (Nat.sub D C.bits) fun d => bind ((b.root.part 2).drop d) fun s =>
  bind (((b.r.mul D b.ig).times 2).drop d) fun q =>
  bif Nat.blt b.h.hi b.r.lo then bind (((b.r.sub b.h).part 2).drop d) fun c =>
    angleOf C false s c q k
  else guard (Nat.blt b.r.hi b.h.lo) <| bind (((b.h.sub b.r).part 2).drop d) fun c =>
    angleOf C true s c q k

/-- **The numbers of one shape.** The table is divided by `2 ^ n`. -/
def shapeParts (C : Constants) (D B W n : ℕ) (L : List Layer) (r y : Span) (k : Shape → ℕ) : ℕ :=
  guard (Nat.ble C.bits D) <| force (Nat.sub D C.bits) fun d => baseOf D r y fun b =>
  columnSpans D b fun cols => rowSpans D b fun rows => factors D n (Nat.sub W B) cols rows fun K =>
  tableRows C.bits D B W L b.h K fun R =>
  angleZero C D b fun A₀ => angleOne C D b fun A₁ => angleTwo C D b fun A₂ =>
  bind (b.r.drop d) fun r' => bind (Span.one C.bits) fun o => bind (b.c.drop d) fun c =>
  bind ((b.c.mul D b.c).drop d) fun c₂ => bind (b.area.drop d) fun δ =>
    k ⟨R, A₀, A₁, A₂, r', o, c, c₂, δ⟩

end QED.FourLoop.SetFourA.Num.NodeShape
end
