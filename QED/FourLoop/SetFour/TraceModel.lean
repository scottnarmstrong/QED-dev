/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceKernel
public import QED.FourLoop.SetFour.TracePack
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The meaning of the trace program

The program of `TraceKernel` works with lists of numbers. Here is the same computation with linear
maps: a state is a finite combination of codes, with coefficients in a commutative ring `C`. The
ring is arbitrary, so the computation can be done with polynomials, with numbers modulo `M`, or
with complex numbers.

* `State`, `op`, `wedge`, `dot`, `tagged`, `vect`, `gam`, `close`, `around`: the steps;
* `Data`: the vectors, their scalar products, the dimension, the mass, and the factor for each
  line; `Data.map`: the image under a ring map;
* `Data.lines`, `Data.sites`, `Data.loopTwo`, `Data.loopOne`: the loops;
* `Arith`: what the proof needs of an arithmetic on numbers; `RepMod`, `RepDom`: the two
  arithmetics; `PolRel`, `ElRel`, `DotRel`, `VecRel`, `DataRel`: a list of numbers represents a
  coefficient, a state, or the data.

These are definitions only.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceModel

/-- A combination of codes. -/
abbrev State (C : Type*) [Semiring C] := ℕ →₀ C

/-- The number of factors of the blade of a code. -/
def grade (c : ℕ) : ℕ := #{j ∈ range 7 | c.testBit j}

/-- The number of factors after the place `i`. -/
def above (c i : ℕ) : ℕ := #{j ∈ range 7 | i < j ∧ c.testBit j}

noncomputable section

section Steps

variable {C : Type*} [CommRing C]

/-- The linear map with given values on the codes. -/
def lift (f : ℕ → State C) : State C →ₗ[C] State C := Finsupp.linearCombination C f

/-- One operation on the codes whose bit `i` is `v` and whose grade is at most `g`: the code `c`
becomes `c + x - y`, with the coefficient `(-1) ^ (n + above c i) * d`. -/
def op (i : ℕ) (v : Bool) (g n x y : ℕ) (d : C) : State C →ₗ[C] State C := lift fun c =>
  if c.testBit i = v ∧ grade c ≤ g then .single (c + x - y) ((-1) ^ (n + above c i) * d) else 0

/-- The antisymmetric product with the generator `i` from the right. -/
def wedge (g n i : ℕ) : State C →ₗ[C] State C :=
  if g = 0 then 0 else op i false (g - 1) n (2 ^ i) 0 1

/-- The contraction with the generator `j`, with the scalar product `d`. -/
def dot (g n j : ℕ) (d : C) : State C →ₗ[C] State C := op j true (g + 1) (n + 1) 0 (2 ^ j) d

/-- The contraction of the factor `j` that leaves the component of the generator `i` in the digit
at `o`. -/
def tagged (g n j i o : ℕ) : State C →ₗ[C] State C :=
  op j true (g + 1) (n + 1) ((i + 1) * 2 ^ o) (2 ^ j) 1

/-- A vector: its integer components in the five generators, and its scalar products with them. -/
structure Vect (C : Type*) where
  /-- The components. -/
  w : ℕ → ℤ
  /-- The scalar products with the generators. -/
  d : ℕ → C

/-- The product with `(-1) ^ n * v` from the right, in grades up to `g`. -/
def vect (g n : ℕ) (v : Vect C) : State C →ₗ[C] State C :=
  ∑ i ∈ range 5, (v.w i : C) • (wedge g n i + tagged g n 5 i 7 + tagged g n 6 i 10) +
    ∑ j ∈ range 5, dot g n j (v.d j)

/-- The product with the matrix of the index `q`, which is opened. -/
def gam (g q : ℕ) : State C →ₗ[C] State C :=
  wedge g 0 (5 + q) + ∑ i ∈ range 5, tagged g 0 i i (7 + 3 * q) +
    op 5 true (g + 1) 1 8192 32 1 + op 6 true (g + 1) 1 8192 64 1

/-- The codes with the digit `i` at `o`, without this digit. -/
def tag (o i : ℕ) : State C →ₗ[C] State C := lift fun c =>
  if (c / 2 ^ o) % 8 = i then .single (c - i * 2 ^ o) 1 else 0

/-- The codes with the factor `δ`, without this factor. -/
def delta : State C →ₗ[C] State C := lift fun c =>
  if c.testBit 13 then .single (c - 8192) 1 else 0

/-- The sum over the index `q` if its matrix is a factor of the blade. -/
def direct (dim : C) (g q : ℕ) : State C →ₗ[C] State C := lift fun c =>
  if c.testBit 13 then 0 else if grade c - 1 ≤ g then
    .single (c - 2 ^ (5 + q)) ((-1) ^ (1 + above c (5 + q)) * (dim - (grade c - 1 : ℕ))) else 0

/-- The product with the matrix of the open index `q`, summed over the index. -/
def close (dim : C) (basis : ℕ → Vect C) (g q : ℕ) : State C →ₗ[C] State C :=
  ∑ i ∈ range 5, vect g 0 (basis i) ∘ₗ tag (7 + 3 * q) (i + 1) +
    (gam g (1 - q) ∘ₗ delta + direct dim g q) ∘ₗ tag (7 + 3 * q) 0

/-- The sum of `γ_ν a γ_ν` over `ν`. -/
def around (dim : C) : State C →ₗ[C] State C := lift fun c =>
  .single c ((-1) ^ (grade c + 1) * (dim - (2 * grade c : ℕ)))

/-- The codes of grade at most `g`. -/
def cut (g : ℕ) : State C →ₗ[C] State C := lift fun c => if grade c ≤ g then .single c 1 else 0

/-- The codes `c` with `c ∧ cm = cv`. -/
def keep (cm cv : ℕ) : State C →ₗ[C] State C := lift fun c =>
  if c &&& cm = cv then .single c 1 else 0

end Steps

/-- What the loops depend on. -/
structure Data (C : Type*) where
  /-- The dimension. -/
  dim : C
  /-- The mass in the numerators of the propagators. -/
  mass : C
  /-- The generators. -/
  basis : ℕ → Vect C
  /-- The momenta of the lines. -/
  line : ℕ → Vect C
  /-- The first photon momentum of the word. -/
  k1 : Vect C
  /-- The second photon momentum of the word. -/
  k3 : Vect C
  /-- The external momentum. -/
  pv : Vect C
  /-- The letters of the word at the five sites: `1`, `3`, `5` are `k1`, `k3`, `pv`, and `11`, `12`
  are the two indices. -/
  st : ℕ → ℕ
  /-- The factor for each line. -/
  x : ℕ → C

/-- Four states: no insertion, `u`, `ρ`, both. -/
structure Four (C : Type*) [Semiring C] where
  /-- No insertion. -/
  s0 : State C
  /-- The site `u` is inserted. -/
  s1 : State C
  /-- The site `ρ` is inserted. -/
  s2 : State C
  /-- Both are inserted. -/
  s3 : State C

namespace Data

variable {C C' : Type*} [CommRing C] [CommRing C']

/-- The image of the data under a ring map. -/
def map (φ : C →+* C') (D : Data C) : Data C' where
  dim := φ D.dim
  mass := φ D.mass
  basis i := ⟨(D.basis i).w, fun j => φ ((D.basis i).d j)⟩
  line i := ⟨(D.line i).w, fun j => φ ((D.line i).d j)⟩
  k1 := ⟨D.k1.w, fun j => φ (D.k1.d j)⟩
  k3 := ⟨D.k3.w, fun j => φ (D.k3.d j)⟩
  pv := ⟨D.pv.w, fun j => φ (D.pv.d j)⟩
  st := D.st
  x i := φ (D.x i)

variable (D : Data C)

/-- The site `q` from the right. The bits of `o` are the open indices. -/
def item (g q o : ℕ) : State C →ₗ[C] State C :=
  if D.st q = 1 then vect g 0 D.k1 else if D.st q = 3 then vect g 0 D.k3 else
    if D.st q = 5 then vect g 0 D.pv else
      if o.testBit (D.st q - 11) then close D.dim D.basis g (D.st q - 11) else gam g (D.st q - 11)

/-- The product with `mass - line i` from the right. -/
def prop (g i : ℕ) : State C →ₗ[C] State C := D.mass • cut g + vect g 1 (D.line i)

/-- The bit of the index at the site `q`, or `0`. -/
def bitq (q : ℕ) : ℕ := if D.st q < 11 then 0 else 2 ^ (D.st q - 11)

/-- The line `i` with all insertions of the sites `3` (`u`) and `4` (`ρ`), with a minus sign if `ρ`
comes before `u`. The factor of the line has the power `2` minus the number of insertions. If `z`
is true, this is the second passage of the line where the loop has been cut: the insertions of the
order `ρ` before `u` across the cut have the minus sign. -/
def lines (ph i : ℕ) (z : Bool) (g : ℕ) (s : Four C) : Four C :=
  let a0 := D.prop (g + 4) i s.s0
  let a1 := D.x i • D.prop (g + 2) i s.s1
  let a2 := D.x i • D.prop (g + 2) i s.s2
  let a3 := D.x i ^ 2 • D.prop g i s.s3
  let lu := D.prop (g + 2) i (D.item (g + 3) 3 ph a0)
  let lr := D.prop (g + 2) i (D.item (g + 3) 4 ph a0)
  let x := if z then lu - a1 else a1 + lu
  let y := if z then lr - a2 else a2 + lr
  let w := D.item (g + 1) 4 (ph ^^^ D.bitq 3) x - D.item (g + 1) 3 (ph ^^^ D.bitq 4) y
  ⟨D.x i ^ 2 • a0, D.x i • (a1 + lu), D.x i • (a2 + lr), a3 + D.prop g i w⟩

/-- The site `q` on all four states. -/
def sites (ph q g : ℕ) (s : Four C) : Four C :=
  ⟨D.item (g + 4) q ph s.s0, D.item (g + 2) q (ph ^^^ D.bitq 3) s.s1,
    D.item (g + 2) q (ph ^^^ D.bitq 4) s.s2, D.item g q (ph ^^^ D.bitq 3 ^^^ D.bitq 4) s.s3⟩

/-- The inner photon around all four states. -/
def photon (s : Four C) : Four C :=
  ⟨around D.dim s.s0, around D.dim s.s1, around D.dim s.s2, around D.dim s.s3⟩

/-- The chosen part of the four states. -/
def choose (part cm cv : ℕ) (s : Four C) : Four C :=
  ⟨if part.testBit 0 then keep cm cv s.s0 else 0, if part.testBit 1 then keep cm cv s.s1 else 0,
    if part.testBit 2 then keep cm cv s.s2 else 0, if part.testBit 3 then keep cm cv s.s3 else 0⟩

/-- The head of the loop with an inner photon, up to the second photon. -/
def headTwo (q0 q1 : ℕ) (a : C) : Four C :=
  let p0 := D.bitq q0
  let s := D.lines 0 2 false 20 ⟨.single 0 a, 0, 0, 0⟩
  let b := D.photon (D.lines p0 3 false 5 (D.sites 0 q0 20 s))
  let c := D.sites 0 q0 5 (D.lines 0 1 false 6 (D.photon s))
  let t : Four C := ⟨D.x 1 ^ 3 • b.s0 + D.x 3 ^ 3 • c.s0, D.x 1 ^ 3 • b.s1 + D.x 3 ^ 3 • c.s1,
    D.x 1 ^ 3 • b.s2 + D.x 3 ^ 3 • c.s2, D.x 1 ^ 3 • b.s3 + D.x 3 ^ 3 • c.s3⟩
  D.sites p0 q1 3 (D.lines p0 4 false 4 t)

/-- The rest of the loop with an inner photon. -/
def tailTwo (q0 q1 q2 : ℕ) (s : Four C) : State C :=
  let p1 := D.bitq q0 ^^^ D.bitq q1
  (D.lines (p1 ^^^ D.bitq q2) 1 true 0 (D.sites p1 q2 1 (D.lines p1 5 false 2 s))).s3

/-- **The loop with an inner photon**, from the coefficient `a` of the unit matrix. -/
def loopTwo (part cm cv q0 q1 q2 : ℕ) (a : C) : State C :=
  D.tailTwo q0 q1 q2 (choose part cm cv (D.headTwo q0 q1 a))

/-- **The loop without inner photon.** -/
def loopOne (q0 q1 q2 : ℕ) (a : C) : State C :=
  let p0 := D.bitq q0
  let p1 := p0 ^^^ D.bitq q1
  (D.sites p1 q2 0 (D.lines p1 5 false 1 (D.sites p0 q1 2 (D.lines p0 4 false 3
    (D.sites 0 q0 5 (D.lines 0 1 false 6 ⟨.single 0 a, 0, 0, 0⟩)))))).s3

end Data

/-! ### Numbers that represent elements of a ring -/

open QED.FourLoop.TraceKernel (Pol El Dot Vec Tab Tabs Read)

/-- What the proof needs of the arithmetic `ad`, `sc`, `dm`. The number `x` represents the element
`a` of `A` if `R x a`, and the numbers `n`, `c`, `h` of a term `(-1) ^ n * c * z ^ h` represent the
element `t` if `T n c h t`. The sign `n` is `0` or `1`. -/
structure Arith {A : Type*} [CommRing A] (ad : ℕ → ℕ → ℕ)
    (sc : ℕ → ℕ → ℕ → ((ℕ → ℕ) → Pol) → Pol) (dm : ℕ → ℕ → ℕ → ℕ) (R : ℕ → A → Prop)
    (T : ℕ → ℕ → ℕ → A → Prop) (dim : A) : Prop where
  zero : R 0 0
  eq_zero : ∀ {a}, R 0 a → a = 0
  add : ∀ {x y a b}, R x a → R y b → R (ad x y) (a + b)
  scal : ∀ {n c h}, ∃ g : ℕ → ℕ, (∀ f, sc n c h f = f g) ∧
    ∀ {t x a}, T n c h t → R x a → R (g x) (t * a)
  unit : ∀ {t x a}, T 0 1 0 t → R x a → R x (t * a)
  sign : ∀ {n}, n < 2 → T n 1 0 ((-1) ^ n)
  mul_sign : ∀ {m n c h t}, T n c h t → T ((m + n) % 2) c h ((-1) ^ m * t)
  pow : ∀ {h t} (n : ℕ), T 0 1 h t → T 0 1 (n * h) (t ^ n)
  dims : ∀ {n} (m : ℕ) {x a}, n < 2 → R x a → R (dm n m x) ((-1) ^ n * (dim - m) * a)

/-- The numbers modulo `M` as elements of `ZMod M`. -/
def RepMod (M x : ℕ) (a : ZMod M) : Prop := (x : ZMod M) = a ∧ x ≤ M

/-- The terms modulo `M`, with `z = 2`. -/
def TermMod (M n c h : ℕ) (t : ZMod M) : Prop := n < 2 ∧ (-1) ^ n * c * 2 ^ h = t

/-- The number `x` is a bound for the polynomial `a`: the value at the point `y` of a polynomial
with larger coefficients. -/
def RepDom {σ : Type*} (y : σ → ℕ) (x : ℕ) (a : MvPolynomial σ ℤ) : Prop :=
  ∃ P : MvPolynomial σ ℕ, TracePack.Dom a P ∧ MvPolynomial.eval y P = x

/-- The bound `c * z ^ h` for a term. -/
def TermDom {σ : Type*} (y : σ → ℕ) (z _n c h : ℕ) (t : MvPolynomial σ ℤ) : Prop :=
  RepDom y (c * z ^ h) t

section Rel

variable {A : Type*} [CommRing A] (R : ℕ → A → Prop) (T : ℕ → ℕ → ℕ → A → Prop)

/-- A list of keys and numbers represents an element of the ring with one more variable for the
keys. -/
inductive PolRel : Pol → AddMonoidAlgebra A ℕ → Prop
  | nil : PolRel .nil 0
  | cons {k c a t P} : R c a → PolRel t P → PolRel (.cons k c t) (.single k a + P)

/-- A list of codes represents a state. -/
inductive ElRel : El → State (AddMonoidAlgebra A ℕ) → Prop
  | nil : ElRel .nil 0
  | cons {s p P t S} : PolRel R p P → ElRel t S → ElRel (.cons s p t) (.single s P + S)

/-- A list of terms represents an element. -/
inductive DotRel : Dot → AddMonoidAlgebra A ℕ → Prop
  | nil : DotRel .nil 0
  | cons {n k c h t d P} : T n c h t → DotRel d P → DotRel (.cons n k c h d) (.single k t + P)

/-- A vector of the program represents a vector. -/
def VecRel (v : Vec) (u : Vect (AddMonoidAlgebra A ℕ)) : Prop :=
  ∃ w d, v = .mk w d ∧ ∀ i < 5, DotRel T (d i) (u.d i) ∧
    (TraceKernel.wt w i = 0 ∧ u.w i = 0 ∨ TraceKernel.wt w i = 1 ∧ u.w i = 1 ∨
      TraceKernel.wt w i = 2 ∧ u.w i = -1)

/-- The arguments of the program represent the data. -/
structure DataRel (dim : A) (basis : ℕ → Vec) (mk mh : ℕ) (lineV : ℕ → Vec) (k1 k3 pv : Vec)
    (st kx sx : ℕ → ℕ) (D : Data (AddMonoidAlgebra A ℕ)) : Prop where
  dim : D.dim = .single 0 dim
  mass : ∃ t, T 0 1 mh t ∧ D.mass = .single mk t
  basis : ∀ i < 5, VecRel T (basis i) (D.basis i)
  line : ∀ i < 6, VecRel T (lineV i) (D.line i)
  k1 : VecRel T k1 D.k1
  k3 : VecRel T k3 D.k3
  pv : VecRel T pv D.pv
  st : ∀ q < 5, st q = D.st q ∧ (D.st q = 1 ∨ D.st q = 3 ∨ D.st q = 5 ∨ D.st q = 11 ∨ D.st q = 12)
  x : ∀ i < 6, ∃ t, T 0 1 (sx i) t ∧ D.x i = .single (kx i) t

end Rel

end

end QED.FourLoop.TraceModel

end
