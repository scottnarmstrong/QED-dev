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

Untrusted functions that compute literals for a family from its label tables and a packed tree:

* `expn` and `mean` compute the lifted numerator after the Gaussian integration, `part` and `soft`
  its leading parts and the one-soft operation, and `num` the numerator of a term in the atoms;
* `grow` rebuilds the tree with its dual vectors and finds the cones, `cone` gives a cone;
* `addLit` adds a definition whose value is a literal.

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

/-- Add the list `l` as `n`, the join of the definitions `n_0`, `n_1`, .. with at most `k` entries
each. -/
def addList {α : Type} [ToExpr α] (n : Name) (k : ℕ) (l : List α) : CommandElabM Unit := do
  let ns := (List.range ((l.length + k - 1) / k)).map fun i => (i, n.appendAfter s!"_{i}")
  for (i, m) in ns do addLit m ((l.drop (k * i)).take k)
  let p ← getCurrNamespace
  let t := toTypeExpr (List α)
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl
    { name := p ++ n
      levelParams := []
      type := t
      value := ns.foldr (fun m e => mkApp3 (mkConst ``List.append [0]) (toTypeExpr α)
        (mkConst (p ++ m.2)) e) (toExpr ([] : List α))
      hints := .abbrev
      safety := .safe }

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
  ((List.range 3).flatMap fun j => [(some j, V (qv a j) + V b, 1), (some j, V (qv b j) + V a, 1)]) ++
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

/-! ### Tree, dual vectors and cones -/

/-- A combination of forms: its values on the simplex and its coefficients. -/
abbrev Row := List ℤ × List (ℕ × ℕ)

/-- The combination `a x + b y`, reduced. -/
def comb (a : ℕ) (x : Row) (b : ℕ) (y : Row) : Row :=
  let v := List.zipWith (fun s t => (a : ℤ) * s + b * t) x.1 y.1
  let l := x.2.foldl (init := y.2.map fun p => (p.1, b * p.2)) fun l p =>
    match l.lookup p.1 with
    | some c => (p.1, c + a * p.2) :: l.filter (·.1 != p.1)
    | none => (p.1, a * p.2) :: l
  let g : ℕ := l.foldl (fun g p => g.gcd p.2) (v.foldl (fun g z => g.gcd z.natAbs) 0)
  (v.map fun z => z / (g : ℤ), l.map fun p => (p.1, p.2 / g))

/-- Fourier-Motzkin elimination of the coordinates `is`, the cheapest first. -/
partial def elim (j : ℕ) (is : List ℕ) (X : List Row) : Option Row :=
  let best (l : List Row) : Option Row := l.foldl (init := none) fun b x =>
    if b.all fun y => x.2.length < y.2.length then some x else b
  let ok (x : Row) : Bool := x.1.zipIdx.all fun p => if p.2 == j then p.1 > 0 else p.1 == 0
  match best (X.filter ok) with
  | some x => some x
  | none =>
    let sp (i : ℕ) := (X.filter fun x => x.1[i]! > 0, X.filter fun x => x.1[i]! < 0)
    let l := is.map fun i => (i, let s := sp i; s.1.length * s.2.length)
    let m := (l.map (·.2)).min?.getD 0
    match l.find? (·.2 == m) with
    | none => none
    | some (i, _) =>
      let (p, n) := sp i
      elim j (is.erase i) (X.filter (·.1[i]! == 0) ++ p.flatMap fun x => (n.filter fun y =>
        (x.2 ++ y.2).length ≤ 6).map fun y => comb y.1[i]!.natAbs x x.1[i]!.natAbs y)

/-- The coordinates on the simplex `V` as combinations of the forms of the path. -/
def dualN (V path : List (List ℤ)) : Option (ℕ × List (List (ℕ × ℕ))) := do
  let X := path.zipIdx.map fun h => (V.map fun v => dot h.1 v, [(h.2, 1)])
  let X := X.foldl (init := []) fun l x =>
    if l.any (·.1 == x.1) || x.1.all (· == 0) then l else x :: l
  let n := List.range V.length
  let co ← n.mapM fun j => (elim j (n.erase j) X).map fun x => (x.1[j]!, x.2)
  let De := co.foldl (fun s c => s.lcm c.1.natAbs) 1
  return (De, co.map fun c => c.2.map fun p => (p.1, p.2 * (De / c.1.natAbs)))

/-- For a ray: the masks and the signs of the exponent pieces, as one number; the pairs of terms in
one class; the pairs of terms with the same order, flat or not. -/
def tab (S : Data) (r : Ray) : ℕ × ℕ × ℕ :=
  let e := (S.terms.flatMap Term.ex).eraseDups.map r.pc
  let bits (l : List Bool) : ℕ := l.foldl (fun a b => 2 * a + b.toNat) 0
  let k := S.terms.map fun X => (r.flat X, r.oP.getD X.u 0)
  let n := List.range k.length
  let sq (f : ℕ → ℕ → Bool) : ℕ := bits (n.flatMap fun i => n.map fun j => f i j)
  let m := r.ms ++ [bits (e.map (0 ≤ ·)), bits (e.map (· ≤ 0))]
  (m.foldl (fun a m => a * 2 ^ 128 + m) 0,
    sq fun i j => i == j || r.cls.any fun c => c.contains i && c.contains j,
    sq fun i j => k[i]! == k[j]!)

/-- The equivalence relation on `n` terms generated by the pairs `B`. -/
def clo (n B : ℕ) : ℕ :=
  (List.range n).foldl (init := B) fun B k => (List.range n).foldl (init := B) fun B i =>
    if B.testBit (n * i + k) then B ||| (B >>> (n * k) % 2 ^ n) <<< (n * i) else B

/-- Nodes left, missing rays left, the cones found, and their table. -/
abbrev St := List ℕ × List ℕ × Array (ℕ × ℕ) × Std.HashMap (ℕ × ℕ) ℕ

/-- The tree from its nodes in preorder (`0` is a leaf, `i + 1` has the form `i`) and the rays
missing in the region of a leaf; a cone is given by the masks and the pairs of its first simplex. -/
partial def grow (R : Array (List ℤ)) (M : Array (ℕ × ℕ × ℕ)) (n : ℕ) (F : Array (List ℤ))
    (path : List (List ℤ)) (rs : List ℕ) : StateT St Option Tree := do
  let (ns, ms, K, C) : St ← get
  match ns with
  | [] => none
  | 0 :: ns =>
    let k : ℕ := (R[0]!).length - rs.length
    let s : List ℕ := rs ++ List.take k ms
    let m := s.foldl (fun m i => (m.1 &&& M[i]!.1, m.2 ||| M[i]!.2.1)) (M[s[0]!]!.1, 0)
    let (c, K, C) : ℕ × Array (ℕ × ℕ) × Std.HashMap (ℕ × ℕ) ℕ := match C[m]? with
      | some c => (c, K, C)
      | none => let g := (m.1, clo n m.2)
        match C[g]? with
        | some c => (c, K, C.insert m c)
        | none => (K.size, K.push g, (C.insert m K.size).insert g K.size)
    set ((ns, List.drop k ms, K, C) : St)
    let (De, co) ← dualN (s.map fun i => R[i]!) path
    return .leaf c s De co
  | (i + 1) :: ns =>
    set ((ns, ms, K, C) : St)
    let h := F[i]!
    let v := rs.map fun i => (i, dot h R[i]!)
    let p ← grow R M n F (h :: path) ((v.filter (·.2 ≥ 0)).map (·.1))
    let q ← grow R M n F (h.map (- ·) :: path) ((v.filter (·.2 ≤ 0)).map (·.1))
    return .node h p q

/-- The cone with all rays that satisfy the conditions, and the groups of terms. -/
def cone (M : Array (ℕ × ℕ × ℕ)) (n : ℕ) (c : ℕ × ℕ) : Cone :=
  let row (i : ℕ) := (List.range n).filter fun j => c.2.testBit (n * i + j)
  let T := (List.range n).map fun i => (row i).map (n - 1 - ·) |>.reverse
  ⟨(List.range M.size).filter fun i => let r := M[i]!
    c.1 &&& r.1 == c.1 && r.2.1 &&& c.2 == r.2.1 && c.2 &&& r.2.2 == c.2, T.reverse.eraseDups⟩

end QED.ThreeLoopE.ThmR.El
