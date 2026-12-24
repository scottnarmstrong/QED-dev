/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRDec
public import Std.Data.HashMap
public import Lean.Elab.Command

/-!
# An elaborator for the data of Theorem R

Untrusted functions that compute literals for a family from its label tables:

* `rdT` reads a label table;
* `expn` and `mean` compute the lifted numerator after the Gaussian integration, `part` and `soft`
  its leading parts and the one-soft operation, and `num` the numerator of a term in the atoms;
* `addLit` and `addList` add definitions whose values are literals.

Nothing here is trusted: everything that is used about a literal is checked by the kernel.
-/

public section

namespace QED.ThreeLoopE.ThmR.El

open Lean Meta Elab Command

/-- Add the definition `n` with the literal `v` as its value. -/
def addLit {α : Type} [ToExpr α] (n : Name) (v : α) : CommandElabM Unit := liftCoreM do
  let e := ShareCommon.shareCommon' (toExpr v)
  addDecl (forceExpose := true) <| .defnDecl
    { name := (← getCurrNamespace) ++ n
      levelParams := []
      type := toTypeExpr α
      value := e
      hints := .abbrev
      safety := .safe }

/-- Add the join of the lists `ls` as `n`; the lists are the definitions `n_0`, `n_1`, .. -/
def addJoin {α : Type} [ToExpr α] (n : Name) (ls : List (List α)) : CommandElabM Unit := do
  let ns := ls.zipIdx.map fun l => (l.1, n.appendAfter s!"_{l.2}")
  for (l, m) in ns do addLit m l
  let p ← getCurrNamespace
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl
    { name := p ++ n
      levelParams := []
      type := toTypeExpr (List α)
      value := ns.foldr (fun m e => mkApp3 (mkConst ``List.append [0]) (toTypeExpr α)
        (mkConst (p ++ m.2)) e) (toExpr ([] : List α))
      hints := .abbrev
      safety := .safe }

/-- Add the list `l` as `n`, in parts with at most `k` entries each. -/
def addList {α : Type} [ToExpr α] (n : Name) (k : ℕ) (l : List α) : CommandElabM Unit :=
  addJoin n ((List.range ((l.length + k - 1) / k)).map fun i => (l.drop (k * i)).take k)

/-! ### Labels -/

/-- An integer literal. -/
partial def rdZ (e : Expr) : MetaM ℤ := do
  let n (e : Expr) : MetaM ℕ :=
    match e.nat? <|> e.rawNatLit? with | some n => pure n | _ => throwError "nat {e}"
  match e.getAppFnArgs with
  | (``Int.ofNat, #[a]) => return .ofNat (← n a)
  | (``Int.negSucc, #[a]) => return .negSucc (← n a)
  | _ => match e.int? with | some z => return z | _ => throwError "int {e}"

/-- A list, through `++`, `rApp` and constants. -/
partial def rdL {α} (f : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  if let .letE _ _ v b _ := e then return ← rdL f (b.instantiate1 v)
  match e.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, a, l]) => return (← f a) :: (← rdL f l)
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return (← rdL f a) ++ (← rdL f b)
  | (_, #[_, a, b]) => return (← rdL f a) ++ (← rdL f b)
  | (n, #[]) => rdL f (← getConstInfo n).value!
  | _ => throwError "list {e}"

/-- A table of labels. -/
def rdT (e : Expr) : MetaM (List (List ℤ × List ℤ)) :=
  rdL (fun e => match e.getAppArgs with
    | #[_, _, a, b] => return (← rdL rdZ a, ← rdL rdZ b)
    | _ => throwError "pair {e}") e

/-! ### Packed polynomials

Base 32; the digits 0 to 8 are the variables, the digit 9 is `d`. -/

/-- Packed polynomials. -/
abbrev Pk := Std.HashMap ℕ ℤ

/-- A packed variable. -/
def V (i : ℕ) : ℕ := 32 ^ i

/-- The power of a variable. -/
def dg (m i : ℕ) : ℕ := m / 32 ^ i % 32

/-- Add a term. -/
def ad (r : Pk) (k : ℕ) (c : ℤ) : Pk := r.insert k (r.getD k 0 + c)

/-- First-order operators: `(y, k, c)` is `c x^k ∂_y`, or `c x^k` without `y`. -/
abbrev Op := List (Option ℕ × ℕ × ℤ)

/-- Remove the terms with coefficient zero. -/
def clr (p : Pk) : Pk := p.filter fun _ c => c != 0

/-- The action of an operator. -/
def act (o : Op) (p : Pk) : Pk :=
  clr <| p.fold (init := {}) fun r m v => o.foldl (init := r) fun r (y, k, c) => match y with
    | none => ad r (m + k) (v * c)
    | some y => let e := dg m y; if e = 0 then r else ad r (m - V y + k) (v * c * e)

/-- Horner scheme in the letters `vs`. -/
partial def horner (ops : Array Op) : List ℕ → List (ℕ × Pk) → Pk
  | _, [] => {}
  | [], M => M.foldl (fun r t => t.2.fold ad r) {}
  | v :: vs, M =>
    let (a, b) := M.partition fun t => dg t.1 v == 0
    (horner ops vs a).fold ad (act ops[v]! (horner ops (v :: vs) (b.map fun t => (t.1 - V v, t.2))))

/-- The number of the variable `q_ab` or `c_ab`. -/
def qv (a b : ℕ) : ℕ := ([3, 4, 5, 4, 6, 7, 5, 7, 8] : List ℕ)[3 * a + b]!

/-- `ℓ² - 2 e ℓ·p` for `p² = -1`, where the old momentum `a` is the row `a` of `B` plus `w a`
times `p`. -/
def den (B : List (List ℤ)) (w l₀ : List ℤ) (e₀ : ℤ) : Op :=
  let l := (List.range 3).map fun i => dot l₀ (B.map (·[i]!))
  let e := e₀ - dot l₀ w
  ((none, 0, 2 * e₀ * dot l₀ w - dot l₀ w ^ 2) :: (List.range 3).flatMap fun a =>
    (none, V a, -2 * e * l[a]!) :: (List.range 3).map fun b =>
      (none, V (qv a b), l[a]! * l[b]!)).filter (·.2.2 != 0)

/-- The insertion of `u_a`. -/
def opU (a : ℕ) : Op :=
  (none, V a, -1) :: (List.range 3).map fun b => (some b, V (qv a b), 1)

/-- The insertion of `q_ab`. -/
def opQ (a b : ℕ) : Op := [(none, V 9 + V (qv a b), 1), (none, V a + V b, -1)] ++
  ((List.range 3).flatMap fun j =>
    [(some j, V (qv a j) + V b, 1), (some j, V (qv b j) + V a, 1)]) ++
  ((List.range 3).flatMap fun j => ((List.range 3).filter (j ≤ ·)).flatMap fun k =>
    [(some (qv j k), V (qv a j) + V (qv b k), 1), (some (qv j k), V (qv b j) + V (qv a k), 1)])

/-- The labels `T`, lifted to the powers `ν`, as a polynomial in the scalar products. -/
def expn (B : List (List ℤ)) (w ν : List ℤ) (L : List (List ℤ)) (e : List ℤ)
    (T : List (List ℤ × List ℤ)) : Pk :=
  clr <| horner (List.zipWith (den B w) L e).toArray (List.range 9) <| T.map fun t =>
    (((List.range 9).map fun i => (ν[i]! - t.1[i]!).toNat * V i).sum, .ofList <|
      t.2.zipIdx.map fun c => (c.2 * V 9, if t.1.sum % 2 = 0 then c.1 else -c.1))

/-- The Gaussian mean. -/
def mean (R : Pk) : Pk :=
  clr <| horner #[opU 0, opU 1, opU 2, opQ 0 0, opQ 0 1, opQ 0 2, opQ 1 1, opQ 1 2, opQ 2 2]
    [8, 7, 5, 2, 6, 4, 1, 3, 0] (R.toList.map fun t => (t.1 % V 9, {(t.1 / V 9 * V 9, t.2)}))

/-- The degrees of a monomial in the three momenta, as one number. -/
def mdeg (m : ℕ) : ℕ := dg m 0 + 2 * dg m 3 + dg m 4 + dg m 5 +
  32 * (dg m 1 + dg m 4 + 2 * dg m 6 + dg m 7) + 1024 * (dg m 2 + dg m 5 + dg m 7 + 2 * dg m 8)

/-- Split into parts which are sums of components for `mdeg`; a part has at most `k` terms or one
component, sorted. The Gaussian mean of a part is a part of the Gaussian mean. -/
def split (k : ℕ) (p : Pk) : List (List (ℕ × ℤ)) :=
  let l := (p.toList.map fun t => (mdeg t.1, t)).mergeSort fun a b =>
    a.1 < b.1 || a.1 == b.1 && a.2.1 ≤ b.2.1
  let g := (l.splitBy fun a b => a.1 == b.1).map (·.map (·.2))
  let g := g.foldr (init := []) fun a s => match s with
    | b :: s => if a.length + b.length ≤ k then (a ++ b) :: s else a :: b :: s
    | [] => [a]
  g.map (·.mergeSort fun a b => a.1 ≤ b.1)

/-! ### Numerators of the terms -/

/-- The part of weight `n` in the variables `l`. -/
def part (l : List ℕ) (n : ℕ) (p : Pk) : Pk := p.filter fun m _ => (l.map (dg m)).sum == n

/-- Twice the one-soft operation. -/
def soft (p : Pk) : Pk := act [(none, V 0, 2), (none, 2 * V 0, -1), (none, V 9 + V 3, 1)] <|
  part [0, 3, 4, 5] 0 <| act [(some 0, 0, 1), (some 1, V 1, -1), (some 2, V 2, -1)] p

/-- `at' i = (a, h)`: the variable `i` is the atom `a` over `h`, or zero for `h = 0`. -/
def num (z : ℤ) (at' : List (ℕ × ℤ)) (p : Pk) : List (List ℤ × List (ℕ × ℕ)) :=
  let g : Std.HashMap ℕ (List (ℕ × ℤ)) := p.fold (init := {}) fun r m c =>
    let k := m % V 9; r.insert k ((m / V 9, c) :: r.getD k [])
  (g.toList.mergeSort (·.1 ≤ ·.1)).filterMap fun (k, l) =>
    let m := at'.zipIdx.map fun t => (t.1, dg k t.2)
    let h := (m.map fun t => t.1.2 ^ t.2).prod
    if h = 0 then none else some ((List.range ((l.map (·.1)).max?.getD 0 + 1)).map fun i =>
      z * (l.lookup i).getD 0 / h, (m.filter (·.2 != 0)).map fun t => (t.1.1, t.2))

end QED.ThreeLoopE.ThmR.El
