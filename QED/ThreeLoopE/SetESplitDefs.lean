/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngine
public import QED.ThreeLoopE.SetEThmRDefs

/-!
# From a term of a density to a product over blocks: the certificate and its check

At fixed photon parameters a term of a `ThmR.Data` is a sum of products of functions of disjoint
sets of electron parameters. `Split` is a certificate for this. Each block (`Fac`) has its electron
lines, its polynomials `U` and `F`, *symbols* `n / U`, and *atoms*, polynomials in the symbols; its
weight is `U ^ (-d/2) * exp (-F/U)`. The numerator of the term is `Σⱼ ∏_b N_{jb}`, with `N_{jb}`
a polynomial in the atoms of the block `b`.

`Split.check` is run by the kernel. It compares integer polynomials in the *symbols*: the variable
`0` is `d / 2`, the variable `i + 1` is the parameter `α i` (`i < p + n`), and then come the
symbols of the blocks, in their order. No denominators are cleared in the numerator.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

namespace CPoly

/-- The constant `1`. -/
def one : CPoly := [([], 1)]

/-- The variable `i`. -/
def var (i : ℕ) : CPoly := [(List.replicate i 0 ++ [1], 1)]

/-- Powers. -/
def pow (P : CPoly) : ℕ → CPoly
  | 0 => one
  | 1 => P
  | k + 2 => mul P (pow P (k + 1))

/-- Product of a list. -/
def prod (ps : List CPoly) : CPoly := ps.foldr mul one

/-- A monomial at the polynomials `s` (and at `0` for the variables beyond the list). -/
def monoSubstL : List CPoly → Mono → CPoly
  | _, [] => one
  | [], e :: m => bif e == 0 then monoSubstL [] m else []
  | q :: s, e :: m => bif e == 0 then monoSubstL s m else mul (pow q e) (monoSubstL s m)

/-- A polynomial at the polynomials `s`. -/
def substL (s : List CPoly) (P : CPoly) : CPoly :=
  sum (P.map fun t => smul t.2 (monoSubstL s t.1))

/-- Equality of polynomials. -/
def eqv (P Q : CPoly) : Bool := allZero (sub (norm P) (norm Q))

/-- The product without collection of equal monomials. -/
def rawMul (P Q : CPoly) : CPoly := P.flatMap fun t => mulT t Q

/-- Substitution without collection of equal monomials. -/
def rawSubst (s : List CPoly) (P : CPoly) : CPoly := P.flatMap fun t => smul t.2 (monoSubstL s t.1)

/-- The number with the digits `m` in base `64`. -/
def code : Mono → ℕ
  | [] => 0
  | e :: m => Nat.add e (Nat.mul 64 (code m))

/-- Equality of large polynomials: the monomials (at most `32` variables, exponents below `64`)
are replaced by numbers, so that the kernel compares numbers and not lists. -/
def eqvCode (P Q : CPoly) : Bool :=
  P.all (fun t => Nat.ble t.1.length 32 && t.1.all (Nat.ble · 63)) &&
    (Q.all (fun t => Nat.ble t.1.length 32 && t.1.all (Nat.ble · 63)) &&
      allZero (sum (P.map (fun t => [([code t.1], t.2)]) ++
        Q.map fun t => [([code t.1], Int.neg t.2)])))

/-- The variables moved up by one place. -/
def up (P : CPoly) : CPoly := P.map fun t => (0 :: t.1, t.2)

/-- A nonzero polynomial with positive coefficients. -/
def pos (P : CPoly) : Bool := !P.isEmpty && P.all fun t => decide (0 < t.2)

/-- A polynomial in `d = 2 h`, given by its coefficients, as a polynomial in the variable `h = 0`:
`c` times `(2 h) ^ k`, with `q = 2 ^ k`. -/
def dPoly : ℕ → ℤ → List ℤ → CPoly
  | _, _, [] => []
  | k, q, a :: c => ([k], a * q) :: dPoly (k + 1) (2 * q) c

/-- `off` variables inserted before the variable `k` of a monomial. -/
def ins (off : ℕ) : ℕ → Mono → Mono
  | 0, m => List.replicate off 0 ++ m
  | _ + 1, [] => []
  | k + 1, e :: m => e :: ins off k m

end CPoly

open CPoly

/-- A block of a split: its electron lines in the numbering of the data, `U` and `F` in the
parameters, the numerators of its symbols `n / U`, and its atoms, polynomials in the variables
`d / 2`, the parameters, and its own symbols. -/
structure Fac where
  lines : List ℕ
  U : CPoly
  F : CPoly
  syms : List CPoly
  atoms : List CPoly
  deriving Inhabited

/-- A certificate for a term with `p` photon and `n` electron parameters. `ex` gives for each piece
`A / B` of the exponent the blocks whose `F / U` add up to it (none if it is constant), `reps`
the atoms of the data in the symbols, and `num` the numerators `N_{jb}`. -/
structure Split where
  p : ℕ
  n : ℕ
  fs : List Fac
  ex : List (List ℕ)
  reps : List (ℕ × CPoly)
  num : List (List CPoly)

/-- The numerators of the variables: `d / 2`, `N` parameters, and the symbols of the blocks. -/
def symNum (N : ℕ) (fs : List Fac) : List CPoly :=
  (List.range (N + 1)).map var ++ fs.flatMap fun f => f.syms.map up

/-- The denominators of the variables. -/
def symDen (N : ℕ) (fs : List Fac) : List CPoly :=
  (List.range (N + 1)).map (fun _ => one) ++ fs.flatMap fun f => f.syms.map fun _ => up f.U

/-- The block contains only photon parameters and its own lines. -/
def Fac.own (p N : ℕ) (f : Fac) : Bool :=
  let L := List.range p ++ f.lines
  let S := 0 :: L.map (· + 1) ++ (List.range f.syms.length).map (N + 1 + ·)
  f.U.usesOnly L && f.F.usesOnly L && f.syms.all (·.usesOnly L) && f.atoms.all (·.usesOnly S)

namespace Split

variable (C : Split)

/-- The number of parameters. -/
def N : ℕ := C.p + C.n

/-- The block with a given number. -/
def fac (b : ℕ) : Fac := C.fs.getD b default

/-- The sum of `F / U` over a list of blocks, as a fraction. -/
def fr : List ℕ → CPoly × CPoly
  | [] => ([], one)
  | b :: l =>
    (add (mul (C.fac b).F (fr l).2) (mul (fr l).1 (C.fac b).U), mul (C.fac b).U (fr l).2)

/-- The number of symbols before the block `b`. -/
def off (b : ℕ) : ℕ := ((C.fs.take b).flatMap Fac.syms).length

/-- The atoms of the block `b` in all symbols. -/
def glob (b : ℕ) : List CPoly :=
  (C.fac b).atoms.map fun P => P.map fun t => (ins (C.off b) (C.N + 1) t.1, t.2)

/-- An atom of the data in the symbols. -/
def rep (a : ℕ) : CPoly := ((C.reps.find? (·.1 == a)).getD (0, [])).2

/-- The lines of the blocks are a partition of the electron lines. -/
def linesOK : Bool :=
  (List.range C.n).all (fun i => C.fs.any fun f => f.lines.contains (C.p + i)) &&
    ((C.fs.map fun f => f.lines.length).sum == C.n &&
      C.fs.all fun f => f.lines.all fun l => decide (C.p ≤ l) && decide (l < C.N))

/-- One piece of the exponent. -/
def exOne (D : ThmR.Data) (e : ℕ × ℕ) (bs : List ℕ) : Bool :=
  pos (D.p e.2) && match bs with
    | [] => usesOnly (D.p e.1) (List.range C.p) && usesOnly (D.p e.2) (List.range C.p)
    | _ => eqv (mul (D.p e.1) (C.fr bs).2) (mul (D.p e.2) (C.fr bs).1)

/-- The exponent: every block with `F ≠ 0` occurs exactly once. -/
def exOK (D : ThmR.Data) (X : ThmR.Term) : Bool :=
  X.ex.length == C.ex.length && (decide C.ex.flatten.Nodup &&
    (C.ex.flatten.all (fun b => decide (b < C.fs.length)) &&
      ((List.range C.fs.length).all (fun b => C.ex.flatten.contains b || (C.fac b).F.isEmpty) &&
        (X.ex.zip C.ex).all fun q => C.exOne D q.1 q.2)))

/-- The atoms of the data: the numerators and the denominators. -/
def repsOK (D : ThmR.Data) (X : ThmR.Term) : Bool :=
  X.num.all (fun m => m.2.all fun q => C.reps.any (·.1 == q.1)) && C.reps.all fun r =>
    eqv (substL (symNum C.N C.fs) r.2) (up (D.at r.1).1) &&
      r.2.all fun t => eqv (monoSubstL (symDen C.N C.fs) t.1) (up (D.p (D.at r.1).2))

/-- The numerator of the term, with the powers of the parameters, in the symbols. -/
def numL (D : ThmR.Data) (X : ThmR.Term) : CPoly :=
  mulT (0 :: (List.range C.N).map fun i => D.nu.getD i 0 - 1, 1) (X.num.flatMap fun m =>
    mul (m.2.foldr (fun q r => mul (pow (C.rep q.1) q.2) r) one) (dPoly 0 1 m.1))

/-- The numerator of the certificate in the symbols. -/
def numR : CPoly :=
  C.num.flatMap fun Ns => ((List.range C.fs.length).map fun b =>
    rawSubst (C.glob b) (Ns.getD b [])).foldr rawMul one

/-- **The check**, run by the kernel. -/
def check (D : ThmR.Data) (X : ThmR.Term) : Bool :=
  C.linesOK && (eqv (D.p X.u) (prod (C.fs.map Fac.U)) && (C.fs.all (fun f => pos f.U) &&
    (C.fs.all (Fac.own C.p C.N) && (C.exOK D X && (C.repsOK D X &&
      (C.num.all (fun Ns => (List.range C.fs.length).all fun b =>
        (Ns.getD b []).usesOnly (List.range (C.fac b).atoms.length)) &&
          eqvCode (C.numL D X) C.numR))))))

/-- The structural part of the check: all of `check` but the comparison of the numerators. -/
def shape (D : ThmR.Data) (X : ThmR.Term) : Bool :=
  C.linesOK && (eqv (D.p X.u) (prod (C.fs.map Fac.U)) && (C.fs.all (fun f => pos f.U) &&
    (C.fs.all (Fac.own C.p C.N) && (C.exOK D X && (C.repsOK D X &&
      C.num.all (fun Ns => (List.range C.fs.length).all fun b =>
        (Ns.getD b []).usesOnly (List.range (C.fac b).atoms.length)))))))

/-- **A valid split**: the structural part of the check passes, and the two numerators have the
same values. The second part may be proved by `check` or in another way. -/
structure Valid (D : ThmR.Data) (X : ThmR.Term) : Prop where
  /-- The structural part. -/
  shape : C.shape D X = true
  /-- The numerators are equal. -/
  num : ∀ v : ℕ → ℝ, (C.numL D X).eval v = C.numR.eval v

end Split

/-! ### Values -/

/-- A term of a density, with the powers of the parameters. -/
noncomputable def _root_.QED.ThreeLoopE.ThmR.Data.letter (D : ThmR.Data) (X : ThmR.Term) {n : ℕ}
    (d : ℂ) (α : Fin n → ℝ) : ℂ :=
  (∏ i : Fin n, (α i : ℂ) ^ (D.nu.getD i 0 - 1)) * D.tval X d (ThmR.ext α)

/-- The variables `h`, `α 0`, `α 1`, …. -/
def vcons (h : ℝ) (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => h
  | i + 1 => α i

/-- The values of the symbols. -/
noncomputable def symVal (N : ℕ) (fs : List Fac) (h : ℝ) (α : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((symNum N fs).getD i []).eval (vcons h α) / ((symDen N fs).getD i []).eval (vcons h α)

/-- All parameters, from those of the photons and those of the listed lines (`1` elsewhere). -/
noncomputable def place {p : ℕ} (a : Fin p → ℝ) (lines : List ℕ) (x : Fin lines.length → ℝ)
    (i : ℕ) : ℝ :=
  if h : i < p then a ⟨i, h⟩ else
    if h : lines.idxOf i < lines.length then x ⟨lines.idxOf i, h⟩ else 1

namespace Fac

variable (f : Fac) (N : ℕ) (h : ℝ) {p : ℕ} (a : Fin p → ℝ)

/-- The atoms of the block as functions of its electron parameters. -/
noncomputable def pt (x : Fin f.lines.length → ℝ) (i : ℕ) : ℝ :=
  (f.atoms.getD i []).eval (symVal N [f] h (place a f.lines x))

/-- The weight of the block. -/
noncomputable def w (x : Fin f.lines.length → ℝ) : ℝ :=
  f.U.eval (place a f.lines x) ^ (-h) *
    Real.exp (-(f.F.eval (place a f.lines x) / f.U.eval (place a f.lines x)))

/-- The value of a polynomial in the atoms of the block. -/
noncomputable def val (P : CPoly) : ℝ :=
  ∫ x in orth (Fin f.lines.length), P.eval (f.pt N h a x) * f.w h a x

/-- The block `f` at the photon parameters `a` is the block `S` of the letter engine. -/
structure IsBlock {T : Table} (S : Block T) : Prop where
  n_eq : f.lines.length = T.n
  atom_eq : ∀ x ∈ orth (Fin T.n), ∀ i < f.atoms.length,
    S.atom i x = f.pt N h a (fun j => x (Fin.cast n_eq j)) i
  w_eq : ∀ x ∈ orth (Fin T.n), S.w x = f.w h a fun j => x (Fin.cast n_eq j)

end Fac

/-- The constant pieces of the exponent. -/
noncomputable def Split.cst (C : Split) (D : ThmR.Data) (X : ThmR.Term) (a : Fin C.p → ℝ) : ℝ :=
  ((X.ex.zip C.ex).map fun q => if q.2 = [] then (CPoly.eval (D.p q.1.1) (place a [] Fin.elim0)) /
    (CPoly.eval (D.p q.1.2) (place a [] Fin.elim0)) else 0).sum

/-- **Soundness of the check** (statement): at fixed photon parameters `a` the term is integrable
over the electron parameters if every factor of every summand is, and its integral is the sum of
the products of the integrals over the blocks. -/
def Split.Sound (C : Split) (D : ThmR.Data) (X : ThmR.Term) : Prop :=
  C.check D X = true → ∀ (d : ℝ) (a : Fin C.p → ℝ), (∀ i, 0 < a i) →
    (∀ Ns ∈ C.num, ∀ b < C.fs.length, IntegrableOn (fun x => (Ns.getD b []).eval
      ((C.fac b).pt C.N (d / 2) a x) * (C.fac b).w (d / 2) a x) (orth _)) →
    IntegrableOn (fun y : Fin C.n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin C.n), D.letter X d (Fin.append a y) =
        (Real.exp (-C.cst D X a) * (C.num.map fun Ns =>
          ∏ b : Fin C.fs.length, (C.fac b).val C.N (d / 2) a (Ns.getD b [])).sum : ℝ)

end QED.ThreeLoopE.Engine
