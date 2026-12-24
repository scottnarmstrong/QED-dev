/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngine
public import QED.ThreeLoopE.SetEThmRElab

/-!
# Certificates of massive two-loop blocks from momentum space

A total derivative in the loop momenta `l₀, l₁`, `Σ ∂/∂lᵢ · (P w)` with `w = p, l₀, l₁`, is a sum
of integrations by parts in the electron parameters and of multiples of the relations of
`massTwoTab`. The functions here compute them: a vector field with polynomial coefficients in
`p · lᵢ`, `lᵢ · lⱼ` is a short list `Fld`, and `cert` gives the primitives and the multipliers in
the atoms of the table, through Gaussian means.

These functions are not trusted: the kernel checks the certificates which they give.

`ofNum` reads the numerator of a term of a data set as a polynomial in the atoms of a block; the
kernel evaluates it.
-/

public section

namespace QED.ThreeLoopE.Engine.MassGen

open QED.Algebra.IBPCert

/-! ### Numerators of data sets -/

/-- The exponent of the variable `i` increased by `e`. -/
@[expose] def bump : ℕ → ℕ → Mono → Mono
  | 0, e, [] => [e]
  | 0, e, a :: m => Nat.add a e :: m
  | i + 1, e, [] => 0 :: bump i e []
  | i + 1, e, a :: m => a :: bump i e m

/-- The coefficients `c` of the powers `k, k + 1, ..` of `d`, times `s`, with the monomial `m` in
the other atoms; `d / 2` is the atom `h`, and `t = 2 ^ k`. -/
@[expose] def ofCoef (h : ℕ) (m : Mono) : ℕ → ℤ → List ℤ → CPoly
  | _, _, [] => []
  | k, t, c :: l => bif intIsZero c then ofCoef h m (Nat.succ k) (Int.mul 2 t) l else
      (bump h k m, Int.mul c t) :: ofCoef h m (Nat.succ k) (Int.mul 2 t) l

/-- One monomial of a data set; `at'` contains `(k, i, s)` if the atom `k` of the data is `s` times
the atom `i` of the block. Atoms which are not in the list are omitted. -/
@[expose] def ofMono (at' : List (ℕ × ℕ × ℤ)) (pre : Mono) (l : List (ℕ × ℕ)) : Mono × ℤ :=
  l.foldr (fun p r => match at'.find? fun t => Nat.beq t.1 p.1 with
    | some t => (bump t.2.1 p.2 r.1, Int.mul (Int.pow t.2.2 p.2) r.2)
    | none => r) (pre, 1)

/-- A numerator of a data set, times the monomial `pre`, in the atoms of a block. -/
@[expose] def ofNum (h : ℕ) (at' : List (ℕ × ℕ × ℤ)) (pre : Mono)
    (l : List (List ℤ × List (ℕ × ℕ))) : CPoly :=
  l.flatMap fun t => let r := ofMono at' pre t.2; ofCoef h r.1 0 r.2 t.1

/-! ### Certificates from fields -/

open ThmR.El

/-- A field: a list of `(3 i + w, e, c)`, for the coefficient `Σ c m d ^ m` times
`(l₀²) ^ e₀ (l₁²) ^ e₁ Π D k ^ (e (2 + k) + ν k)` of the vector `w` in the momentum `i`. Here `w`
is `p, l₀, l₁` for `0, 1, 2`, and `D k` is the denominator of the line `k`, of power `ν k`. -/
abbrev Fld := List (ℕ × List ℤ × List ℤ)

/-- The product of packed polynomials. -/
def mulP (p q : Pk) : Pk :=
  clr <| p.fold (init := {}) fun r a x => q.fold (init := r) fun r b y => ad r (a + b) (x * y)

/-- The scalar product of the vectors `a`, `b` in `p, l₀, l₁`, a monomial with its coefficient. -/
def sp : ℕ → ℕ → ℕ × ℤ
  | 0, 0 => (0, -1)
  | 0, b + 1 => (V b, 1)
  | a + 1, 0 => (V a, 1)
  | a + 1, b + 1 => (V (qv a b), 1)

/-- A sum of monomials. -/
def ofL (l : List (ℕ × ℤ)) : Pk := clr <| l.foldl (fun r t => ad r t.1 t.2) {}

/-- The component `j` of a momentum. -/
def comp (v : ℤ × ℤ) (j : ℕ) : ℤ := if j = 0 then v.1 else v.2

/-- The denominator `(v · l)² - 2 p · (v · l)` of a line. -/
def denP (v : ℤ × ℤ) : Pk := ofL <| [0, 1].flatMap fun i =>
  (V i, -2 * comp v i) :: [0, 1].map fun j => (V (qv i j), comp v i * comp v j)

/-- `w · ∂/∂lⱼ` of the denominator of a line. -/
def gradP (v : ℤ × ℤ) (w j : ℕ) : Pk := ofL <|
  ((sp 0 w).1, -2 * comp v j * (sp 0 w).2) :: [0, 1].map fun i =>
    ((sp (i + 1) w).1, 2 * comp v j * comp v i * (sp (i + 1) w).2)

/-- `∂/∂lⱼ · (P w)`. -/
def divP (w j : ℕ) (P : Pk) : Pk :=
  let o : Op := (if w = j + 1 then [(none, V 9, 1)] else []) ++
    (some j, (sp 0 w).1, (sp 0 w).2) :: [0, 1].map fun b =>
      (some (qv j b), (sp (b + 1) w).1, (if b = j then 2 else 1) * (sp (b + 1) w).2)
  act o P

/-- The primitives, and the multipliers of the relations `A S = H`, `A R = 1`, before the
translation to atoms. -/
def raw (q : List (ℤ × ℤ)) (ν : List ℕ) (F : Fld) : List Pk × List Pk :=
  let D := q.map denP
  let pw (P : Pk) (n : ℕ) : Pk := (List.range n).foldl (fun r _ => mulP r P) (ofL [(0, 1)])
  let bas : List Pk := ofL [(V 3, 1)] :: ofL [(V 6, 1)] :: D
  let ex (e : List ℤ) : List ℕ := (e.zip (0 :: 0 :: ν)).map fun t => (t.1 + t.2).toNat
  let prd (e : List ℕ) : Pk := (bas.zip e).foldl (fun r t => mulP r (pw t.1 t.2)) (ofL [(0, 1)])
  let cf (c : List ℤ) : Pk := ofL (c.zipIdx.map fun t => (t.2 * V 9, t.1))
  let fld (i w : ℕ) : Pk := clr <| F.foldl (init := {}) fun r t =>
    if t.1 = 3 * i + w then (mulP (cf t.2.2) (prd (ex t.2.1))).fold ad r else r
  let prim (k : ℕ) : Pk := clr <| F.foldl (init := {}) fun r t =>
    let g := gradP (q.getD k (0, 0)) (t.1 % 3) (t.1 / 3)
    if g.isEmpty then r else
      let e := (ex t.2.1).modify (k + 2) (· - 1)
      (mulP (cf t.2.2) (mulP g (prd e))).fold (fun r m c => ad r m (-c)) r
  let S := [0, 1].map fun i => (List.range 3).map fun w => (w, fld i w)
  let sumP (l : List Pk) : Pk := l.foldl (fun r p => p.fold ad r) {}
  let mS := S.map fun l => sumP <| l.map fun t => act [(none, (sp 0 t.1).1, 2 * (sp 0 t.1).2)] t.2
  let mR := S.flatMap fun l => [0, 1].map fun j => sumP <| l.map fun t => divP t.1 j t.2
  ((List.range q.length).map fun k => mean (prim k), (mS ++ mR).map fun p => mean (clr p))

/-- The degree of a monomial in `R`. -/
def degR (m : ℕ) : ℕ := dg m 3 + dg m 4 + dg m 6

/-- A packed polynomial in the atoms of `massTwoTab q`, times `2 ^ K` and the powers of the
parameters. The variables of `mean` are `S₀, S₁`, `R / 2` and `d`. -/
def out (ν : List ℕ) (K : ℕ) (p : Pk) : CPoly :=
  (p.toList.map fun (m, c) =>
    (ν.map (· - 1) ++ [0, 0, dg m 3, dg m 6, dg m 1, dg m 0, dg m 4, dg m 9],
      c * 2 ^ (K + dg m 9) / 2 ^ degR m)).mergeSort fun a b => a.1 ≤ b.1

/-- **The primitives and the multipliers** for the block with the momenta `q` and the powers `ν`,
from a field; both are scaled by `2 ^ K`. -/
def cert (q : List (ℤ × ℤ)) (ν : List ℕ) (K : ℕ) (F : Fld) : List CPoly × List CPoly :=
  let r := raw q ν F
  (r.1.map (out ν K), r.2.map (out ν K))

end QED.ThreeLoopE.Engine.MassGen
