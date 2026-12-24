/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
public import QED.Algebra.IBPCertPoly

/-!
# The letter engine: blocks, certificates, and the statement of their soundness

A *block* is an integral over the parameters `x` of `n` electron lines at fixed photon parameters,
of a polynomial in finitely many *atoms* (functions of `x`, such as `x i * R i j`, `R i j`, or
constants such as `d / 2` and the photon parameters) times a weight `w` (such as `U ^ (-d/2)`).
Its computable part, a `Table`, gives the derivatives `x k * ∂ₖ` of the atoms and of `log w` as
integer polynomials in the atoms, and a list of polynomial relations between the atoms.

A `LetterCert` asks the kernel to check one polynomial identity
`kDen * data - kNum * value = Σ ibp kₗ primₗ + Σ multⱼ * relⱼ`, where `ibp k P` is the polynomial
whose integral against `w` vanishes (integration by parts in `x k`). `LetterCert.Sound` states
the conclusion: the letter `data` is integrable and its integral is `kNum / kDen` times that of
`value`. Here this is only stated; the proof is in a later module.

Polynomials are lists of terms `(exponents, coefficient)`; the exponent list `m` stands for
`Π atomᵢ ^ mᵢ`. Arithmetic merges lists sorted by the lexicographic order of exponents (padded with
zeros), so that equal monomials meet and cancel; soundness never depends on the order.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

/-- A monomial: the exponents of the atoms `0, 1, 2, …`. -/
abbrev Mono := List ℕ

/-- A polynomial with integer coefficients in the atoms. -/
abbrev CPoly := List (Mono × ℤ)

/-- Lexicographic comparison of exponent lists, padded with zeros. -/
def mcmp : Mono → Mono → Ordering
  | [], q => bif q.all (· == 0) then .eq else .lt
  | a :: p, [] => bif (a :: p).all (· == 0) then .eq else .gt
  | a :: p, b :: q =>
    match natCmp a b with
    | .eq => mcmp p q
    | o => o

/-- Product of monomials. -/
def madd : Mono → Mono → Mono
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => Nat.add a b :: madd p q

/-- The value of a monomial at the atoms `v`. -/
noncomputable def Mono.eval : Mono → (ℕ → ℝ) → ℝ
  | [], _ => 1
  | e :: m, v => v 0 ^ e * Mono.eval m fun i => v (i + 1)

namespace CPoly

/-- The value of a polynomial at the atoms `v`. -/
noncomputable def eval (P : CPoly) (v : ℕ → ℝ) : ℝ := (P.map fun t => (t.2 : ℝ) * t.1.eval v).sum

/-- Merge step (structural recursion on both lists, as `LinComb.addCons`). -/
def addCons (t : Mono × ℤ) (ts : CPoly) (rec : CPoly → CPoly) : CPoly → CPoly
  | [] => t :: ts
  | u :: us =>
    match mcmp t.1 u.1 with
    | .lt => t :: rec (u :: us)
    | .gt => u :: addCons t ts rec us
    | .eq =>
      let c := Int.add t.2 u.2
      bif intIsZero c then rec us else (t.1, c) :: rec us

/-- Sum of polynomials. -/
def add : CPoly → CPoly → CPoly
  | [], q => q
  | t :: ts, q => addCons t ts (add ts) q

/-- One round of pairwise sums. -/
def pairs : List CPoly → List CPoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => add p q :: pairs rest

/-- Balanced sum: `fuel` rounds of pairwise sums, then a right fold. -/
def sumTree : ℕ → List CPoly → CPoly
  | 0, ps => ps.foldr add []
  | k + 1, ps =>
    match ps with
    | [] => []
    | [p] => p
    | p :: q :: rest => sumTree k (pairs (p :: q :: rest))

/-- Sum of a list of polynomials. -/
def sum (ps : List CPoly) : CPoly := sumTree 40 ps

/-- Normal form: sorted, equal monomials combined, zero terms dropped. -/
def norm (P : CPoly) : CPoly := sum (P.map fun t => bif intIsZero t.2 then [] else [t])

/-- Product with one term. -/
def mulT (t : Mono × ℤ) (P : CPoly) : CPoly := P.map fun u => (madd t.1 u.1, Int.mul t.2 u.2)

/-- Product of polynomials. -/
def mul (P Q : CPoly) : CPoly := sum (P.map fun t => mulT t Q)

/-- Product with an integer. -/
def smul (c : ℤ) (P : CPoly) : CPoly := P.map fun t => (t.1, Int.mul c t.2)

/-- Difference of polynomials. -/
def sub (P Q : CPoly) : CPoly := add P (smul (-1) Q)

/-- Whether every coefficient vanishes. -/
def allZero (P : CPoly) : Bool := P.all fun t => intIsZero t.2

/-- Whether only the atoms in `l` occur in a monomial placed at the atoms `k, k + 1, …`. -/
def monoUses (l : List ℕ) : ℕ → Mono → Bool
  | _, [] => true
  | k, e :: m => (e == 0 || l.contains k) && monoUses l (k + 1) m

/-- Whether only the atoms in `l` occur. -/
def usesOnly (P : CPoly) (l : List ℕ) : Bool := P.all fun t => monoUses l 0 t.1

/-- `Σⱼ ∂ⱼ X^m * D (j + l)` with `X^m` moved up by `l` places: the derivation `D` applied to the
monomial `X^m` placed at the atoms `l, l + 1, …`. -/
def monoDer (D : ℕ → CPoly) : ℕ → Mono → CPoly
  | _, [] => []
  | l, e :: m =>
    add (bif e == 0 then [] else mulT (List.replicate l 0 ++ (e - 1) :: m, (e : ℤ)) (D l))
      (mulT (List.replicate l 0 ++ [e], 1) (monoDer D (l + 1) m))

/-- The derivation with values `D i` on the atoms. -/
def derivation (D : ℕ → CPoly) (P : CPoly) : CPoly :=
  sum (P.map fun t => smul t.2 (monoDer D 0 t.1))

end CPoly

open CPoly

/-- The computable part of a block: `n` lines; `datom k i` is `x k * ∂ₖ` of atom `i`; `dlog k`
is `x k * ∂ₖ log w`; `rels` vanish at every point; the atoms in `consts` do not depend on `x`. -/
structure Table where
  /-- The number of integration variables (electron lines). -/
  n : ℕ
  /-- `x k * ∂ₖ` of the atom `i`. -/
  datom : ℕ → ℕ → CPoly
  /-- `x k * ∂ₖ log w`. -/
  dlog : ℕ → CPoly
  /-- Relations between the atoms. -/
  rels : List CPoly
  /-- The atoms that are constants (`d / 2`, photon parameters). -/
  consts : List ℕ

/-- The polynomial `P + x k ∂ₖ P + P * x k ∂ₖ log w`: its product with `w` is `∂ₖ (x k * P * w)`,
whose integral vanishes. -/
def Table.ibp (T : Table) (k : ℕ) (P : CPoly) : CPoly :=
  add (add P (derivation (T.datom k) P)) (mul (T.dlog k) P)

/-- A block with table `T`: atoms and weight as functions of the parameters, with the derivatives
that the table claims, the relations, and integrability of every polynomial against `w`. -/
structure Block (T : Table) where
  /-- The atoms as functions of the parameters. -/
  atom : ℕ → (Fin T.n → ℝ) → ℝ
  /-- The weight. -/
  w : (Fin T.n → ℝ) → ℝ
  deriv_atom : ∀ x ∈ orth (Fin T.n), ∀ (k : Fin T.n) (i : ℕ),
    HasDerivAt (fun t => atom i (Function.update x k t))
      ((x k)⁻¹ * (T.datom k i).eval fun j => atom j x) (x k)
  deriv_w : ∀ x ∈ orth (Fin T.n), ∀ k : Fin T.n,
    HasDerivAt (fun t => w (Function.update x k t))
      ((x k)⁻¹ * ((T.dlog k).eval fun j => atom j x) * w x) (x k)
  integrable : ∀ P : CPoly,
    IntegrableOn (fun x => (P.eval fun j => atom j x) * w x) (orth (Fin T.n))
  rels_zero : ∀ x ∈ orth (Fin T.n), ∀ r ∈ T.rels, (r.eval fun j => atom j x) = 0
  atom_const : ∀ i ∈ T.consts, ∀ x ∈ orth (Fin T.n), ∀ y ∈ orth (Fin T.n), atom i x = atom i y

namespace Block

variable {T : Table} (S : Block T)

/-- The atoms at a point. -/
def pt (x : Fin T.n → ℝ) : ℕ → ℝ := fun j => S.atom j x

/-- The value of a polynomial: its integral against the weight. -/
noncomputable def val (P : CPoly) : ℝ := ∫ x in orth (Fin T.n), P.eval (S.pt x) * S.w x

end Block

/-- A certificate for one letter: `kDen * data - kNum * value` is a sum of integrations by parts
`(line, primitive)` and of multiples of the relations of the table (in their order). -/
structure LetterCert where
  /-- The letter: its numerator times the powers of the parameters, in the atoms. -/
  data : CPoly
  /-- Numerator of the constant `κ`, in the constant atoms. -/
  kNum : CPoly
  /-- Denominator of the constant `κ`, in the constant atoms. -/
  kDen : CPoly
  /-- The value numerator. -/
  value : CPoly
  /-- The primitives, with their lines. -/
  prim : List (ℕ × CPoly)
  /-- The multipliers of the relations. -/
  mult : List CPoly

/-- The kernel check of a certificate against a table. -/
def LetterCert.check (T : Table) (C : LetterCert) : Bool :=
  C.kNum.usesOnly T.consts && C.kDen.usesOnly T.consts && C.prim.all (fun p => p.1 < T.n) &&
    allZero (sub (sub (sub (mul C.kDen C.data) (mul C.kNum C.value))
      (sum (C.prim.map fun p => T.ibp p.1 p.2))) (sum (List.zipWith mul C.mult T.rels)))

/-- **Soundness of a certificate** (statement): if the check passes and `kDen ≠ 0`, the letter
is integrable against the weight, and its value is `kNum / kDen` times the value of `value`. -/
def LetterCert.Sound (T : Table) (C : LetterCert) : Prop :=
  ∀ S : Block T, C.check T = true → ∀ x₀ ∈ orth (Fin T.n), C.kDen.eval (S.pt x₀) ≠ 0 →
    IntegrableOn (fun x => C.data.eval (S.pt x) * S.w x) (orth (Fin T.n)) ∧
      S.val C.data = C.kNum.eval (S.pt x₀) / C.kDen.eval (S.pt x₀) * S.val C.value

end QED.ThreeLoopE.Engine
