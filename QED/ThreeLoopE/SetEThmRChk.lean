/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRDefs

/-!
# The checker

Integer checks, meant for evaluation in the kernel. Per ray: orders and masks of the minimal
monomials (F), and the cancellation of the terms of order `0` (V). Per cone: a common minimal
monomial of every polynomial, signs of the exponent pieces, and the groups of terms. Per leaf of the
tree: the coordinates on a simplex spanned by rays of a cone.
-/

@[expose] public section

namespace QED.ThreeLoopE.ThmR

/-! ### (F) for one ray -/

/-- The mask of the monomials of order `o`; `none` if one has a smaller order. -/
def maskOf (v : List ℤ) (o : ℤ) : Poly → Option ℕ
  | [] => some 0
  | m :: p => match maskOf v o p with
    | none => none
    | some r => if idot m.1 v = o then some (2 * r + 1) else
        if o < idot m.1 v then some (2 * r) else none

/-- No monomial has an order below `o`. -/
def ordOK (v : List ℤ) (o : ℤ) (p : Poly) : Bool := p.all fun m => decide (o ≤ idot m.1 v)

/-- Orders and masks of all polynomials are right. -/
def masksOK (v : List ℤ) : List Poly → List ℤ → List ℕ → Bool
  | [], [], [] => true
  | p :: P, o :: os, k :: ks => (maskOf v o p == some k) && masksOK v P os ks
  | _, _, _ => false

/-- Orders of all atoms are right. -/
def ordsOK (v : List ℤ) : List (Poly × ℕ) → List ℤ → Bool
  | [], [] => true
  | p :: P, o :: os => ordOK v o p.1 && ordsOK v P os
  | _, _ => false

/-! ### Arithmetic of polynomials -/

/-- Sum of exponent lists. -/
def ladd : List ℕ → List ℕ → List ℕ
  | a :: m, b :: v => (a + b) :: ladd m v
  | [], v => v
  | m, [] => m

/-- Sum of coefficient lists. -/
def cadd : List ℤ → List ℤ → List ℤ
  | a :: m, b :: v => (a + b) :: cadd m v
  | [], v => v
  | m, [] => m

/-- Product of polynomials. -/
def pmul (p q : Poly) : Poly := p.flatMap fun a => q.map fun b => (ladd a.1 b.1, a.2 * b.2)

/-- Negative of a polynomial. -/
def pneg (p : Poly) : Poly := p.map fun a => (a.1, -a.2)

/-- Go on with a list whose first constructor is evaluated. -/
def fc {β γ : Type} (l : List β) (f : List β → γ) : γ :=
  match l with
  | [] => f []
  | a :: l => f (a :: l)

/-- Insert a monomial and collect; no insertion is left unevaluated. -/
def ins {γ : Type} (add : γ → γ → γ) (m : List ℕ) (c : γ) (l : List (List ℕ × γ)) :
    List (List ℕ × γ) :=
  List.rec (motive := fun _ => List (List ℕ × γ)) [(m, c)] (fun a p ih =>
    if m = a.1 then (m, add c a.2) :: p else fc ih fun u => a :: u) l

/-- Collect equal monomials. -/
def colS {γ : Type} (add : γ → γ → γ) (l : List (List ℕ × γ)) :
    List (List ℕ × γ) → List (List ℕ × γ) :=
  List.rec (motive := fun _ => List (List ℕ × γ) → List (List ℕ × γ)) (fun t => t)
    (fun a _ ih t => fc (ins add a.1 a.2 t) ih) l

/-- Collect equal monomials, for long lists in parts by a weight. -/
def colB {γ : Type} (add : γ → γ → γ) (l : List (List ℕ × γ)) : List (List ℕ × γ) :=
  let K := l.length / 32 + 1
  (List.range K).flatMap fun j =>
    colS add (l.filter fun m => m.1.foldr (fun a s => a + 7 * s) 0 % K == j) []

/-- Collect equal monomials of a polynomial. -/
def col : Poly → Poly := colB Int.add

/-- All collected coefficients vanish. -/
def isZero (p : Poly) : Bool := (col p).all fun a => a.2 == 0

/-! ### (V) for one ray -/

/-- The leading part of the polynomial `k` on the ray. -/
def Data.lP (S : Data) (r : Ray) (k : ℕ) : Poly := lead r.v (r.oP.getD k 0) (S.p k)

/-- The leading part of the numerator of the atom `a` on the ray. -/
def Data.lN (S : Data) (r : Ray) (a : ℕ) : Poly :=
  lead r.v (r.oN.getD a 0) (S.at a).1

/-- Equality of polynomials. -/
def peq (p q : Poly) : Bool := isZero (p ++ pneg q)

/-- `N_a / P_a = N_b / P_b` for the leading parts. -/
def Data.feq (S : Data) (r : Ray) (a b : ℕ) : Bool :=
  peq (pmul (S.lN r a) (S.lP r (S.at b).2))
    (pmul (S.lN r b) (S.lP r (S.at a).2))

/-- The table of representatives is right, from the atom `a` on. -/
def Data.repOK (S : Data) (r : Ray) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, 0 :: l => peq (S.lN r a) (S.lP r (S.at a).2) && S.repOK r (a + 1) l
  | a, (b + 1) :: l => (b == a || S.feq r a b) && S.repOK r (a + 1) l

/-- Add `k` at the place `i`. -/
def addAt : ℕ → ℕ → List ℕ → List ℕ
  | 0, k, [] => [k]
  | 0, k, a :: l => (a + k) :: l
  | i + 1, k, [] => 0 :: addAt i k []
  | i + 1, k, a :: l => a :: addAt i k l

/-- A monomial of atoms, in the representatives. -/
def symM (r : Ray) (m : List (ℕ × ℕ)) : List ℕ :=
  m.foldr (fun p l => match r.rep.getD p.1 0 with | 0 => l | b + 1 => addAt b p.2 l) []

/-- All collected coefficients vanish. -/
def vanC (l : List (List ℕ × List ℤ)) : Bool := (colB cadd l).all fun a => a.2.all fun x => x == 0

/-- The monomials of order `-k` of a term. -/
def Data.crit (S : Data) (r : Ray) (k : ℕ) (X : Term) : List (List ℤ × List (ℕ × ℕ)) :=
  X.num.filter fun m => S.oM r X m.2 + k == 0

/-- The leading exponent as one fraction. -/
def exFrac (S : Data) (r : Ray) (l : List (ℕ × ℕ)) : Poly × Poly :=
  l.foldr (fun e q => if r.pc e = 0 then
    (col (pmul q.1 (S.lP r e.2) ++ pmul (S.lP r e.1) q.2), col (pmul q.2 (S.lP r e.2))) else q)
    ([], [([], 1)])

/-- Equal leading parts of `U` and of the exponent; pieces that agree are left out. -/
def Data.sameExp (S : Data) (r : Ray) (X Y : Term) : Bool :=
  let l := (X.ex.zip Y.ex).filter fun e => e.1 != e.2
  let p := exFrac S r (l.map Prod.fst ++ X.ex.drop Y.ex.length)
  let q := exFrac S r (l.map Prod.snd ++ Y.ex.drop X.ex.length)
  peq (S.lP r X.u) (S.lP r Y.u) && peq (pmul p.1 q.2) (pmul q.1 p.2)

/-- The term with a given number. -/
def Data.tm (S : Data) (i : ℕ) : Term := S.terms.getD i ⟨0, [], []⟩

/-- (V) at order `-k` for a class of terms. -/
def Data.classOK (S : Data) (r : Ray) (k : ℕ) (c : List ℕ) : Bool :=
  (c.all fun i => (S.crit r k (S.tm i)).isEmpty) ||
  ((c.all fun i => S.sameExp r (S.tm i) (S.tm (c.headD 0))) &&
    vanC ((c.flatMap fun i => S.crit r k (S.tm i)).map fun m => (symM r m.2, m.1)))

/-- (F) for one ray. -/
def Data.rayF (S : Data) (r : Ray) : Bool := masksOK r.v S.P r.oP r.ms && ordsOK r.v S.atoms r.oN

/-- (V) for one ray. -/
def Data.rayV (S : Data) (r : Ray) : Bool :=
  (S.terms.all fun X => r.flat X || X.num.all fun m => decide (0 ≤ S.oM r X m.2)) &&
    (r.rep.length == S.atoms.length) && S.repOK r 0 r.rep && r.cls.all (S.classOK r 0)

/-- The margin: `δ = a / b`, radius `p / q`, on every ray where the term is not flat. -/
def Data.margOK (S : Data) (p q a b : ℕ) (r : Ray) : Bool :=
  S.terms.all fun X => r.flat X || decide (2 * (q : ℤ) * a * (r.v.foldr (fun x s => |x| + s) 0) +
    b * p * |r.oP.getD X.u 0| ≤ 2 * q * b)

/-- Sizes, positive coefficients, and range of all indices. -/
def Data.wfOK (S : Data) (n : ℕ) : Bool :=
  (S.nu.length == n) && (S.nu.all fun a => decide (1 ≤ a)) &&
    (S.P.all fun p => p.all fun m => decide (0 < m.2)) && decide (0 < S.P.length) &&
    (S.atoms.all fun a => decide (a.2 < S.P.length)) && S.terms.all fun X =>
      decide (X.u < S.P.length) &&
      (X.ex.all fun e => decide (e.1 < S.P.length) && decide (e.2 < S.P.length)) &&
      X.num.all fun m => m.2.all fun p => decide (p.1 < S.atoms.length)

/-! ### Cones -/

/-- Entrywise `and`. -/
def zland : List ℕ → List ℕ → List ℕ
  | a :: l, b :: m => Nat.land a b :: zland l m
  | _, _ => []

/-- The common minimal monomials on a cone. -/
def masks : List Ray → List ℕ
  | [] => []
  | [r] => r.ms
  | r :: l => zland r.ms (masks l)

/-- A group on a cone: same flat faces and orders of `U`; made of classes on every other ray. -/
def Data.grpOK (S : Data) (rs : List Ray) (g : List ℕ) : Bool :=
  rs.all fun r =>
    let X := S.tm (g.headD 0)
    let f := r.flat X
    (g.all fun i => r.flat (S.tm i) == f && r.oP.getD (S.tm i).u 0 == r.oP.getD X.u 0) &&
      (f || (r.cls.filter fun c => c.all g.contains).flatten.isPerm g)

/-- The ray used for a number out of range. -/
def ray0 : Ray := ⟨[], [], [], [], [], []⟩

/-- All conditions on a cone. -/
def Data.coneOK (S : Data) (R : List Ray) (c : Cone) : Bool :=
  let rs := c.rs.map fun i => R.getD i ray0
  let M := masks rs
  (c.rs.all fun i => decide (i < R.length)) && (M.length == S.P.length) &&
    (M.all fun k => k != 0) &&
    (S.terms.all fun X => X.ex.all fun e =>
      (rs.all fun r => decide (0 ≤ r.pc e)) || rs.all fun r => decide (r.pc e ≤ 0)) &&
    c.gr.flatten.isPerm (List.range S.terms.length) && c.gr.all (S.grpOK rs)

/-! ### The tree -/

/-- A combination of the path forms. -/
def comb (path : List (List ℤ)) (l : List (ℕ × ℕ)) : List ℤ :=
  l.foldr (fun p s => cadd ((path.getD p.1 []).map fun x => (p.2 : ℤ) * x) s) []

/-- Add `v ⊗ D` to a matrix. -/
def addOuter : List ℤ → List ℤ → List (List ℤ) → List (List ℤ)
  | a :: v, D, r :: M => cadd (D.map fun x => a * x) r :: addOuter v D M
  | _, _, M => M

/-- The matrix `∑ v ⊗ D`. -/
def outer : List (List ℤ) → List (List ℤ) → List (List ℤ) → List (List ℤ)
  | v :: V, D :: Ds, M => addOuter v D (outer V Ds M)
  | _, _, M => M

/-- `M = De • 1`, row by row; `i` is the number of the row. -/
def isDiag (De : ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | i, r :: M => (cadd r (List.replicate i 0 ++ [-De])).all (fun x => x == 0) && isDiag De (i + 1) M

/-- A leaf: the coordinates are nonnegative and invert the simplex. -/
def leafOK (n : ℕ) (R : List (List ℤ)) (C : List (List ℕ)) (path : List (List ℤ))
    (c : ℕ) (sx : List ℕ) (De : ℕ) (co : List (List (ℕ × ℕ))) : Bool :=
  (De != 0) && (sx.length == n) && (co.length == n) && sx.all (C.getD c []).contains &&
    decide (c < C.length) &&
    isDiag De 0 (outer (sx.map fun i => R.getD i []) (co.map (comb path)) (List.replicate n []))

/-- The tree covers the space. -/
def treeOK (n : ℕ) (R : List (List ℤ)) (C : List (List ℕ)) : List (List ℤ) → Tree → Bool
  | path, .leaf c sx De co => leafOK n R C path c sx De co
  | path, .node h p q => treeOK n R C (h :: path) p && treeOK n R C (h.map (fun x => -x) :: path) q

end QED.ThreeLoopE.ThmR
