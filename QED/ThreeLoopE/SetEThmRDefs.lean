/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCRay
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Densities given by integer data

A density is a finite sum of terms `num * U ^ (-d/2) * exp (-∑ A/B)`. All `U`, `A`, `B` are
polynomials with positive coefficients in the parameters; the numerator is a polynomial in `d` and
in finitely many quotients `N / P` ("atoms"). `Data.dens` is the density.
Variables are numbered by `ℕ`; a parameter vector is extended by `1`.
-/

@[expose] public section

namespace QED.ThreeLoopE.ThmR

/-- A polynomial: exponent lists and integer coefficients. -/
abbrev Poly := List (List ℕ × ℤ)

/-- One term: index of the polynomial `U`, exponent pieces `A / B`, numerator with coefficients in
`ℤ[d]` and powers of the atoms. -/
structure Term where
  u : ℕ
  ex : List (ℕ × ℕ)
  num : List (List ℤ × List (ℕ × ℕ))

/-- A density: polynomials `P`, atoms `N / P`, powers `nu`, terms. -/
structure Data where
  P : List Poly
  atoms : List (Poly × ℕ)
  nu : List ℕ
  terms : List Term

/-- One ray with its tables: orders and masks of the minimal monomials of `P`, orders of the atoms,
representatives of the leading atoms (`0`: the atom is `1`), classes of terms. -/
structure Ray where
  v : List ℤ
  oP : List ℤ
  ms : List ℕ
  oN : List ℤ
  rep : List ℕ
  cls : List (List ℕ)

/-- One cone: its rays, and the groups of terms. -/
structure Cone where
  rs : List ℕ
  gr : List (List ℕ)

inductive Tree where
  | leaf (c : ℕ) (sx : List ℕ) (De : ℕ) (co : List (List (ℕ × ℕ)))
  | node (h : List ℤ) (p q : Tree)

def idot : List ℕ → List ℤ → ℤ
  | a :: m, b :: v => (a : ℤ) * b + idot m v
  | _, _ => 0

/-- The part of order `o` on the ray `v`. -/
def lead (v : List ℤ) (o : ℤ) (p : Poly) : Poly := p.filter fun m => decide (idot m.1 v = o)

/-- The order of an exponent piece `A / B` on a ray. -/
def Ray.pc (r : Ray) (e : ℕ × ℕ) : ℤ := r.oP.getD e.1 0 - r.oP.getD e.2 0

/-- The term is flat on the ray: a piece of its exponent has negative order. -/
def Ray.flat (r : Ray) (X : Term) : Bool := X.ex.any fun e => decide (r.pc e < 0)

/-- The polynomial with a given number. -/
def Data.p (S : Data) (k : ℕ) : Poly := S.P.getD k []

/-- The numerator and the number of the denominator of an atom. -/
def Data.at (S : Data) (a : ℕ) : Poly × ℕ := S.atoms.getD a ([], 0)

/-- The order of an atom on a ray. -/
def Data.oA (S : Data) (r : Ray) (a : ℕ) : ℤ := r.oN.getD a 0 - r.oP.getD (S.at a).2 0

/-- The order of a numerator monomial of a term on a ray, at `d = 4`, parameters included. -/
def Data.oM (S : Data) (r : Ray) (X : Term) (m : List (ℕ × ℕ)) : ℤ :=
  m.foldr (fun p s => (p.2 : ℤ) * S.oA r p.1 + s) (idot S.nu r.v - 2 * r.oP.getD X.u 0)

/-! ### Values -/

/-- The value of a monomial. -/
noncomputable def evM : List ℕ → (ℕ → ℂ) → ℂ
  | [], _ => 1
  | a :: m, x => x 0 ^ a * evM m fun i => x (i + 1)

/-- The value of a polynomial. -/
noncomputable def ev (p : Poly) (x : ℕ → ℂ) : ℂ := (p.map fun m => (m.2 : ℂ) * evM m.1 x).sum

/-- The value of a coefficient, a polynomial in `d`. -/
noncomputable def evC : List ℤ → ℂ → ℂ
  | [], _ => 0
  | a :: c, d => a + d * evC c d

/-- The value of a monomial in the atoms. -/
noncomputable def Data.evA (S : Data) (m : List (ℕ × ℕ)) (x : ℕ → ℂ) : ℂ :=
  (m.map fun p => (ev (S.at p.1).1 x / ev (S.p (S.at p.1).2) x) ^ p.2).prod

/-- One term, without the powers of the parameters. -/
noncomputable def Data.tval (S : Data) (X : Term) (d : ℂ) (x : ℕ → ℂ) : ℂ :=
  (X.num.map fun m => evC m.1 d * S.evA m.2 x).sum * ev (S.p X.u) x ^ (-d / 2) *
    Complex.exp (-(X.ex.map fun e => ev (S.p e.1) x / ev (S.p e.2) x).sum)

/-- A parameter vector, extended by `1`. -/
noncomputable def ext {n : ℕ} (α : Fin n → ℝ) (i : ℕ) : ℂ := if h : i < n then (α ⟨i, h⟩ : ℂ) else 1

/-- **The density.** -/
noncomputable def Data.dens (S : Data) {n : ℕ} (d : ℂ) (α : Fin n → ℝ) : ℂ :=
  (∏ i : Fin n, (α i : ℂ) ^ (S.nu.getD i 0 - 1)) * (S.terms.map fun X => S.tval X d (ext α)).sum

end QED.ThreeLoopE.ThmR
