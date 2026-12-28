/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceModel
public import QED.FourLoop.SetFour.TraceShare
public import QED.FourLoop.SetFour.TraceLetters

/-!
# The meaning of the trace program for a sum of words

Words with the same letters at the sites that are still to come share their state. So the program
works with a family of states, one for each number of letters (`TraceLetters`).

* `mark`, `subst`: the product with a component `v_μ` of a vector, for a new index `μ` and for the
  sum over an open index;
* `Cols`: a state for each number of letters; `each`: a step that reads the letter at a site;
* `letterS`, `compS`: the matrix of a letter, and the component of a vector in its place;
* `letterC`, `compC`, `propC`, `cutC`: the same for all states;
* `Quad`, `lineC`: the four families, and a line with all insertions;
* `runC`: a list of steps;
* `ColRel`, `QuadRel`, `ShareRel`: lists of numbers represent families of states and the data.

These are definitions only.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceModel

noncomputable section

variable {C : Type*} [CommRing C]

/-- The product with `(-1) ^ n * v_μ` for the vector with the components `w` and a new index `μ`
with the digit at `o`. -/
def mark (n o : ℕ) (w : ℕ → ℤ) : State C →ₗ[C] State C :=
  ∑ i ∈ range 5, ((-1) ^ n * (w i : C)) • lift fun c => .single (c + (i + 1) * 2 ^ o) 1

/-- The product with `v_μ`, summed over the open index `μ` with the name `q`. The index is the
component of a generator, or it is equal to the other open index, or its matrix is a factor of the
blade. -/
def subst (q : ℕ) (v : Vect C) : State C →ₗ[C] State C :=
  ∑ i ∈ range 5, v.d i • tag (7 + 3 * q) (i + 1) +
    (mark 0 (7 + 3 * (1 - q)) v.w ∘ₗ delta +
      ∑ i ∈ range 5, (v.w i : C) • op i false 7 0 (2 ^ i) 0 1 ∘ₗ
        op (5 + q) true 7 0 0 (2 ^ (5 + q)) 1) ∘ₗ tag (7 + 3 * q) 0

/-- A state for each number of letters. -/
abbrev Cols (C : Type*) [Semiring C] := ℕ →₀ State C

/-- The step `f z` for the letter `z` at the site `s`. -/
def each (s : ℕ) (f : ℕ → State C →ₗ[C] State C) : Cols C →ₗ[C] Cols C :=
  Finsupp.lsum C fun r => Finsupp.lsingle (pass r s) ∘ₗ f (dg r s)

/-- The same step for all states. -/
def all (f : State C →ₗ[C] State C) : Cols C →ₗ[C] Cols C :=
  Finsupp.lsum C fun r => Finsupp.lsingle r ∘ₗ f

variable (D : Data C)

/-- The vector of a letter. -/
def Data.vecOf (z : ℕ) : Vect C := if z ≤ 1 then D.k1 else if z ≤ 3 then D.k3 else D.pv

/-- The matrix of the letter `z`, in grades up to `g`. -/
def Data.letterS (g z : ℕ) : State C →ₗ[C] State C :=
  if z ≤ 5 then vect g 0 (D.vecOf z) else
    if z ≤ 7 then close D.dim D.basis g (z - 6) else gam g (z - 8)

/-- The component `v_μ` in place of the matrix `γ_μ` of the letter `z`. The scalar products of `v`
with the vectors of the letters are `e`. -/
def compS (v : Vect C) (e : ℕ → C) (z : ℕ) : State C →ₗ[C] State C :=
  if z ≤ 5 then e z • LinearMap.id else
    if z ≤ 7 then subst (z - 6) v else mark 0 (7 + 3 * (z - 8)) v.w

/-- The matrix of the letter at the site `s`. -/
def Data.letterC (g s : ℕ) : Cols C →ₗ[C] Cols C := each s (D.letterS g)

/-- The component `v_μ` in place of the letter at the site `s`. -/
def compC (v : Vect C) (e : ℕ → C) (s : ℕ) : Cols C →ₗ[C] Cols C := each s (compS v e)

/-- The product with `mass - line i`. -/
def Data.propC (g i : ℕ) : Cols C →ₗ[C] Cols C := all (D.prop g i)

/-- The grades up to `g`. -/
def cutC (g : ℕ) : Cols C →ₗ[C] Cols C := all (cut g)

/-- Four families of states: no insertion, `u`, `ρ`, both. -/
structure Quad (C : Type*) [Semiring C] where
  /-- No insertion. -/
  s0 : Cols C
  /-- The site `u` is inserted. -/
  s1 : Cols C
  /-- The site `ρ` is inserted. -/
  s2 : Cols C
  /-- Both are inserted. -/
  s3 : Cols C

/-- **A line with all insertions** of the sites `3` (`u`) and `4` (`ρ`), with a minus sign if `ρ`
comes before `u`. The number `g` counts the factors that follow, and `e i z` is the scalar product
of the line `i` with the letter `z`. If no factor follows, only the family with both insertions is
kept. -/
def Data.lineC (e : ℕ → ℕ → C) (i g : ℕ) (s : Quad C) : Quad C :=
  let co := compC (D.line i) (e i)
  let b1 := D.propC (g + 1) i s.s1
  let b2 := D.propC (g + 1) i s.s2
  let g1 := D.letterC (g + 3) 3 s.s0
  let g2 := D.letterC (g + 3) 4 s.s0
  let a0 := D.propC (g + 2) i s.s0
  let a := cutC (g + 1) a0
  let t3 := D.x i • (D.propC g i s.s3 + D.letterC g 4 s.s1 - D.letterC g 3 s.s2) +
    D.propC g i (D.letterC (g + 1) 4 g1 - D.letterC (g + 1) 3 g2) +
      (2 : C) • (co 4 (cutC g b1) - co 3 (cutC g b2) + co 3 (cutC g g2) - co 4 (cutC g g1))
  if g = 0 then ⟨0, 0, 0, t3⟩ else
  ⟨D.x i • a0, D.x i • (b1 + cutC (g + 1) g1) + (2 : C) • co 3 a,
    D.x i • (b2 + cutC (g + 1) g2) + (2 : C) • co 4 a,
    t3⟩

/-- A map on all four families. The argument is the number of insertions that are still to come. -/
def Quad.map (h : ℕ → Cols C →ₗ[C] Cols C) (s : Quad C) : Quad C :=
  ⟨h 2 s.s0, h 1 s.s1, h 1 s.s2, h 0 s.s3⟩

/-- **A list of steps.** -/
def Data.runC (e : ℕ → ℕ → C) : TraceKernel.Steps → Quad C → Quad C
  | .done, s => s
  | .line i t, s => Data.runC e t (D.lineC e i t.factors s)
  | .prop i t, s => Data.runC e t (s.map fun n => D.propC (t.factors + n) i)
  | .site q t, s => Data.runC e t (s.map fun n => D.letterC (t.factors + n) q)
  | .photon t, s => Data.runC e t (s.map fun _ => all (around D.dim))
  | .flip t, s => Data.runC e t (s.map fun n => (if n = 1 then (-1 : C) else 1) • LinearMap.id)
  | .square i t, s => Data.runC e t (s.map fun _ => D.x i ^ 2 • LinearMap.id)

/-- The sites of the letters are less than `5`, and the numbers of the lines less than `6`. -/
def StepsOk : TraceKernel.Steps → Prop
  | .done => True
  | .line i t => i < 6 ∧ StepsOk t
  | .prop i t => i < 6 ∧ StepsOk t
  | .site q t => q < 5 ∧ StepsOk t
  | .photon t => StepsOk t
  | .flip t => StepsOk t
  | .square i t => i < 6 ∧ StepsOk t

/-- The image of the four families under a ring map. -/
def Quad.base {C' : Type*} [CommRing C'] (φ : C →+* C') (s : Quad C) : Quad C' :=
  let f : Cols C → Cols C' :=
    Finsupp.mapRange (Finsupp.mapRange φ (map_zero φ)) Finsupp.mapRange_zero
  ⟨f s.s0, f s.s1, f s.s2, f s.s3⟩

/-! ### Numbers that represent families of states -/

section Rel

open QED.FourLoop.TraceKernel (Dot Vec Col)

variable {A : Type*} [CommRing A] (R : ℕ → A → Prop) (T : ℕ → ℕ → ℕ → A → Prop)

/-- A list of pairs represents a family of states. The letters of each pair are fine. -/
inductive ColRel : Col → Cols (AddMonoidAlgebra A ℕ) → Prop
  | nil : ColRel .nil 0
  | cons {r a t S X} : Fine r → ElRel R a S → ColRel t X → ColRel (.cons r a t) (.single r S + X)

/-- Four lists represent four families. -/
def QuadRel (q : TraceKernel.Quad) (Q : Quad (AddMonoidAlgebra A ℕ)) : Prop :=
  ∃ a b c d, q = .mk a b c d ∧ ColRel R a Q.s0 ∧ ColRel R b Q.s1 ∧ ColRel R c Q.s2 ∧
    ColRel R d Q.s3

/-- The arguments of the program represent the data. The program has `X / 2` for the factor `X` of
a line. -/
structure ShareRel (dim : A) (basis : ℕ → Vec) (k1 k3 pv : Vec) (mk mh : ℕ) (lineV : ℕ → Vec)
    (lineD : ℕ → ℕ → Dot) (kx sx : ℕ → ℕ) (D : Data (AddMonoidAlgebra A ℕ))
    (e : ℕ → ℕ → AddMonoidAlgebra A ℕ) : Prop where
  dim : D.dim = .single 0 dim
  mass : ∃ t, T 0 1 mh t ∧ D.mass = .single mk t
  basis : ∀ i < 5, VecRel T (basis i) (D.basis i)
  k1 : VecRel T k1 D.k1
  k3 : VecRel T k3 D.k3
  pv : VecRel T pv D.pv
  line : ∀ i < 6, VecRel T (lineV i) (D.line i)
  dots : ∀ i < 6, ∀ z ≤ 5, DotRel T (lineD i z) (e i z)
  x : ∀ i < 6, ∃ t, T 0 1 (sx i) t ∧ D.x i = .single (kx i) (2 * t)

end Rel

end

end QED.FourLoop.TraceModel

end
