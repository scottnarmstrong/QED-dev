/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeContract
public import QED.FourLoop.SetFourA.Num.NodePhoton
public import QED.FourLoop.SetFourA.Num.NodeShape
public import QED.FourLoop.SetFourA.Num.NodeSide

/-!
# The integrand at a node, and the sum over the scales of a shape

`nodeValue` computes two nonnegative numbers whose difference is the closed form of the integrand,
multiplied by `48 π / 2 ^ n`. `shapeValue` adds these
numbers for all scales of the shape, multiplies by the remaining factor, and packs the two ends into
one number for the test `NodeChunk.chunk`.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeValue
open Eval NodeSpan NodeParts NodeShape NodeSide NodeDilog NodePhoton NodeContract

/-- The last step: the quotient of the photons by the square of `d`, times the two sums. -/
def closeNode (P : ℕ) (k : Span → Span → ℕ) (F d p m : Span) : ℕ :=
  quotient P F (d.mul P d) fun f => k (f.mul P p) (f.mul P m)

/-- The sums over the table, for the scale in the form `up`. The powers of `exp (-2 x)` have the
exponents `0, …, 4`, multiplied by `exp (8 x)` in the lower form. -/
def tableNode (C : Constants) (W : ℕ) (H : Shape) (S : Scale) (k : Span → Span → ℕ)
    (s₀ s₁ s₂ : Side) (e₀ e₁ e₂ G F t₂ : Span) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (contractSix C.bits W H.rows s₀.electron s₁.electron s₂.electron e₀ e₁ e₂
      G s₀.loop s₁.loop s₂.loop (Span.one C.bits)
      (t₂.mul C.bits t₂) (t₂.mul C.bits S.square) t₂ S.square (Span.one C.bits)
      (closeNode C.bits k F (H.area.add (S.square.mul C.bits H.square))))
    (contractSix C.bits W H.rows s₀.electron s₁.electron s₂.electron e₀ e₁ e₂
      G s₀.loop s₁.loop s₂.loop (Span.one C.bits)
      (Span.one C.bits) S.square t₂ (t₂.mul C.bits S.square) (t₂.mul C.bits t₂)
      (closeNode C.bits k F ((S.square.mul C.bits H.area).add H.square)))
    S.up

/-- The dilogarithms and the photons. -/
def sumsNode (C : Constants) (W : ℕ) (H : Shape) (S : Scale) (k : Span → Span → ℕ)
    (s₀ s₁ s₂ : Side) (e₀ e₁ e₂ : Span) : ℕ :=
  dilogSum C H.a₀ H.a₁ H.a₂ s₀ s₁ s₂ fun G => photonSum C S s₀ s₁ s₂ fun F =>
    tableNode C W H S k s₀ s₁ s₂ e₀ e₁ e₂ G F (S.square.mul C.bits S.square)

/-- The three angles. -/
def anglesNode (C : Constants) (W : ℕ) (H : Shape) (S : Scale) (k : Span → Span → ℕ)
    (s₀ s₁ s₂ : Side) : ℕ :=
  angleRow C S H.a₀ H.d₁ H.d₂ s₁ s₂ fun e₀ => angleRow C S H.a₁ H.d₂ H.d₀ s₂ s₀ fun e₁ =>
    angleRow C S H.a₂ H.d₀ H.d₁ s₀ s₁ fun e₂ => sumsNode C W H S k s₀ s₁ s₂ e₀ e₁ e₂

/-- **The integrand at one node**, as a difference. -/
def nodeValue (C : Constants) (W : ℕ) (H : Shape) (S : Scale) (k : Span → Span → ℕ) : ℕ :=
  sideParts C S H.d₀ fun s₀ => sideParts C S H.d₁ fun s₁ => sideParts C S H.d₂ fun s₂ =>
    anglesNode C W H S k s₀ s₁ s₂

/-- The numbers of a scale with `P` places instead of `P + d`. -/
def dropScale (d : ℕ) (S : Scale) (k : Scale → ℕ) : ℕ :=
  bind (S.square.drop d) fun a => bind (S.length.drop d) fun b => bind (S.double.drop d) fun c =>
    k ⟨S.up, a, b, c⟩

/-- The sum over the scales. -/
def scaleSum (C : Constants) (W d : ℕ) (H : Shape) (k : Span → Span → ℕ) :
    List Scale → Span → Span → ℕ :=
  @List.rec Scale (fun _ => Span → Span → ℕ) (fun p m => k p m) fun S _ ih p m =>
    dropScale d S fun S => nodeValue C W H S fun p' m' =>
      bind (p.add p') fun p => bind (m.add m') fun m => ih p m

/-- The two ends of the difference `p - m`, times the factor `c / 2 ^ z` of the shape: the lower end
plus `2 ^ M` times the upper end, where both have `Q` binary places and are increased by `O`. -/
def packValue (P z Q O M : ℕ) (c p m : Span) : ℕ :=
  guard (Nat.ble Q (Nat.add P z)) <|
  bind ((p.mul P c).drop (Nat.sub (Nat.add P z) Q)) fun p =>
  bind ((m.mul P c).drop (Nat.sub (Nat.add P z) Q)) fun m =>
  force (Nat.sub (Nat.add O p.lo) m.hi) fun u =>
  guard (and (Nat.ble m.hi (Nat.add O p.lo)) (Nat.blt u (Nat.pow 2 M))) <|
    Nat.add u (Nat.shiftLeft (Nat.sub (Nat.add O p.hi) m.lo) M)

/-- **The contribution of a shape.** The table is divided by `2 ^ n`, and `c` is the factor of the
shape, multiplied by `2 ^ z`. -/
def shapeValue (C : Constants) (D B W n z Q O M d : ℕ) (L : List NodeTable.Layer) (l : List Scale)
    (r y c : Span) : ℕ :=
  shapeParts C D B W n L r y fun H =>
    scaleSum C W d H (packValue C.bits z Q O M c) l ⟨0, 0⟩ ⟨0, 0⟩

end QED.FourLoop.SetFourA.Num.NodeValue
end
