/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.SparseUnit.Basic
public meta import Lean.Elab.Command

/-!
# The elimination for a sparse system modulo 31

The command `sparse_unit nm := T n order ord` finds the elimination for the system of the `n`
equations `T.r i`, where `T.r : ℕ → List (ℕ × ℕ)`, and proves

* `nm : ∀ y : ℕ → ZMod 31, (∀ i < n, rowSum y (T.r i) = 0) → ∀ c < n, y c = 0`.

The equations are read from the definitions `T.r0`, `T.r1`, … of the lists, and the kernel has to
find these lists as the values of `T.r`.

The string `ord` after `order` has the equation and the column of each pivot. The multipliers are
computed here, with the rows as numbers as in `Sys.test`. Then each row is a constant `nm.row k`,
and the kernel computes it again from the equation and from the rows before. Three rows are stored
in one number `nm.word j`.
-/

public meta section

namespace QED.Algebra.SparseUnit

open Lean Elab Command

/-! ### The elimination -/

/-- The inverse modulo `31`. -/
def inv31 (a : ℕ) : ℕ := a ^ 29 % 31

/-- The numbers below `2 ^ 15` that are written in a string, each with three digits to the base
`32` (`0` to `9` and `a` to `v`). -/
def readOrder (s : String) : Array ℕ := Id.run do
  let mut r := #[]
  let mut v := 0
  let mut j := 0
  for c in s.toList do
    let d := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    v := 32 * v + d
    j := j + 1
    if j == 3 then
      r := r.push v
      v := 0
      j := 0
  return r

/-- The digits modulo `1023`, as in `Sys.fold`. -/
def foldW (R A : ℕ) : ℕ := (A &&& (1023 * R)) + ((A >>> 10) &&& (63 * R))

/-- The digits modulo `31`, as in `Sys.red`. -/
def redW (R A : ℕ) : ℕ :=
  let B := foldW R (foldW R A)
  (B + (((33 * (B + R)) >>> 10) &&& (63 * R))) &&& (31 * R)

/-- The elimination in the equation `A`, a number with digits below `31`, for the pivot `k`: the
multipliers of the rows `U` of the earlier pivots, and the inverse of the pivot. -/
partial def reduceRow (n R k : ℕ) (U : Array ℕ) (A : ℕ) : Array (ℕ × ℕ) × ℕ :=
  let rec go (V b : ℕ) (ts : Array (ℕ × ℕ)) : Array (ℕ × ℕ) × ℕ :=
    let s := V.log2 / 16
    let j := n - 1 - s
    let d := (V >>> (16 * s)) % 31
    if V == 0 || k < j then (ts, 0) else
      if j == k then (ts, inv31 d) else
        let mask := 1 <<< (16 * s) - 1
        if d == 0 then go (V &&& mask) b ts else
          let c := 31 - d
          let ts := ts.push (j, c)
          if b + 30 * c > 65535 then go ((foldW R V + c * U[j]!) &&& mask) (1086 + 30 * c) ts
          else go ((V + c * U[j]!) &&& mask) (b + 30 * c) ts
  go A 30 #[]

/-! ### The expressions -/

def natE (n : ℕ) : Expr := mkRawNatLit n

def natT : Expr := mkConst ``Nat

def pairT : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) natT natT

def listE (α : Expr) (l : Array Expr) : Expr :=
  l.foldr (mkApp3 (mkConst ``List.cons [.zero]) α) (mkApp (mkConst ``List.nil [.zero]) α)

def boolE (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)

/-- The proof of `b = true` by evaluation. -/
def reflE : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (boolE true)

/-- The proof of `a = b` for numbers by evaluation. -/
def eqE (a b : Expr) : Expr := mkApp3 (mkConst ``Nat.eq_of_beq_eq_true) a b reflE

/-- A definition for this file. -/
def addDef (n : Name) (t v : Expr) : CoreM Unit :=
  addDecl <| .defnDecl
    { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }

def addThm (n : Name) (t v : Expr) : CoreM Unit :=
  addDecl <| .thmDecl { name := n, levelParams := [], type := t, value := v }

/-- The constants for the system `rE` with the rows `rows` and the order `ord` of the pivots, see
the head of the file. -/
def addUnit (nm : Name) (n : ℕ) (rE : Expr) (rows : Array (Array (ℕ × ℕ))) (ord : Array ℕ) :
    CoreM Unit := do
  unless ord.size == 2 * n && rows.size == n do throwError "the order has not the right length"
  -- the system
  let mut pos := Array.replicate n 0
  for k in [0:n] do pos := pos.set! ord[2 * k + 1]! (n - 1 - k)
  let P := pos.foldr (fun s a => a <<< 14 + s) 0
  let C := (Array.range n).foldl (fun a k => a <<< 14 + ord[2 * k + 1]!) 0
  let R := (2 ^ (16 * n) - 1) / 65535
  let sN := nm ++ `sys
  let S := mkConst sN
  let hR := eqE (mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.mul) (natE 65535) (natE R))
    (natE 1)) (mkApp2 (mkConst ``Nat.pow) (natE 2) (mkApp2 (mkConst ``Nat.mul) (natE 16) (natE n)))
  addDef sN (mkConst ``Sys) (mkAppN (mkConst ``Sys.mk) #[natE n, rE, natE P, natE C, natE R, hR])
  -- the rows
  let rowT := mkApp (mkConst ``Row) S
  let mut U : Array ℕ := Array.mkEmpty n
  let mut terms := 0
  let mut folds := 0
  let mut time := 0
  -- the last rows, which are not stored yet, and their expressions from that of the number `u`
  let mut last : Array (ℕ × (Expr → Expr)) := #[]
  for k in [0:n] do
    let t0 ← IO.monoMsNow
    let i := ord[2 * k]!
    let A := redW R <| rows[i]!.foldl (fun a e => a + (e.2 % 31) <<< (16 * pos[e.1]!)) 0
    let (l, e) := reduceRow n R k U A
    if e == 0 then throwError "the pivot {k} is zero"
    let mut V := e * A
    let mut b := 30 * e
    let mut ts : Array (Option (ℕ × ℕ)) := #[]
    for (j, m) in l do
      let c := m * e % 31
      if b + 30 * c > 65535 then
        V := foldW R V
        b := 1086
        ts := ts.push none
      V := V + c * U[j]!
      b := b + 30 * c
      ts := ts.push (some (j, c))
    let u := redW R V
    U := U.push u
    time := time + (← IO.monoMsNow) - t0
    let t := ts.foldr (fun o t => match o with
      | none => mkApp2 (mkConst ``Comb.fold) S t
      | some (j, c) => mkApp4 (mkConst ``Comb.cons) S (natE c) (mkConst (.num (nm ++ `row) j)) t)
      (mkApp (mkConst ``Comb.nil) S)
    last := last.push (u, fun u => mkApp3 (mkConst ``Row.mk) S u
      (mkAppN (mkConst ``Sys.good_of_test) #[S, natE i, natE e, u, t, reflE]))
    if last.size == 3 || k + 1 == n then
      let w := .num (nm ++ `word) (k / 3)
      addDef w natT (natE (last.foldr (fun x a => a <<< 5 + x.1) 0))
      for h : a in [0:last.size] do
        addDef (.num (nm ++ `row) (k + 1 - last.size + a)) rowT
          (last[a].2 (mkApp3 (mkConst ``Sys.part) S (mkConst w) (natE (5 * a))))
      last := #[]
    terms := terms + l.size
    folds := folds + ts.size - l.size
  -- the solution
  let zero (s : ℕ) := mkApp2 (mkConst ``Sys.Zero) S (natE s)
  let mut h := mkApp (mkConst ``Sys.zero_zero) S
  let size := 64
  for j in [0:(n + size - 1) / size] do
    let s := size * j
    let s' := min n (s + size)
    let l := listE rowT <| (Array.range (s' - s)).map fun i =>
      mkConst (.num (nm ++ `row) (n - 1 - s - i))
    addThm (.num (nm ++ `zero) j) (zero s')
      (mkAppN (mkConst ``Sys.Zero.list) #[S, l, natE s, h, reflE])
    h := mkConst (.num (nm ++ `zero) j)
  addThm (nm ++ `order) (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool)
    (mkApp2 (mkConst ``Sys.order) S (natE n)) (boolE true)) reflE
  addThm (nm ++ `small) (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool)
    (mkApp2 (mkConst ``Sys.small) S (natE n)) (boolE true)) reflE
  logInfo m!"{n} equations with {rows.foldl (· + ·.size) 0} entries, {terms} multipliers, \
    {folds} reductions, {U.foldl (· + ·.log2) 0 / 8} bytes in the rows, elimination {time} ms"

/-- The theorem of the commands. -/
def finish (nm : Name) (n : ℕ) (r nE : Term) : CommandElabM Unit := runTermElabM fun _ => do
  let t ← Term.elabType (← `(∀ y : ℕ → ZMod 31, (∀ i < $nE, rowSum y ($r i) = 0) →
    ∀ c < $nE, y c = 0))
  Term.synthesizeSyntheticMVarsNoPostponing
  addThm nm (← instantiateMVars t) <| mkAppN (mkConst ``Sys.eq_zero) #[mkConst (nm ++ `sys),
    mkConst (.num (nm ++ `zero) ((n + 63) / 64 - 1)), mkConst (nm ++ `order),
    mkConst (nm ++ `small)]

/-- The value of a definition. -/
def valOf (c : Name) : CoreM Expr := do
  match (← getEnv).find? c with
  | some (.defnInfo d) => return d.value
  | _ => throwError "{c} is not a definition with a value which can be read"

/-- A numeral. -/
partial def natOf (e : Expr) : CoreM ℕ :=
  match e with
  | .lit (.natVal n) => return n
  | .mdata _ e => natOf e
  | .const c _ => do natOf (← valOf c)
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then natOf e.appFn!.appArg! else
    throwError "not a numeral: {e}"

/-- A list of pairs of numerals. Long lists are written with `let`. -/
partial def rowOf (e : Expr) : CoreM (Array (ℕ × ℕ)) :=
  let rec go (e : Expr) (r : Array (ℕ × ℕ)) : CoreM (Array (ℕ × ℕ)) := do
    match e with
    | .mdata _ e => go e r
    | .letE _ _ v b _ => go (b.instantiate1 v) r
    | .const c _ => go (← valOf c) r
    | _ => match e.getAppFnArgs with
      | (``List.nil, _) => return r
      | (``List.cons, #[_, a, l]) => match a.consumeMData.getAppFnArgs with
        | (``Prod.mk, #[_, _, c, v]) => go l (r.push (← natOf c, ← natOf v))
        | _ => throwError "not a pair: {a}"
      | _ => throwError "not a list"
  go e #[]

/-- `sparse_unit nm := T n order ord`, see the head of the file. -/
elab "sparse_unit " nm:ident " := " T:ident n:num &"order" o:str : command => do
  let k := n.getNat
  let (.str T' "r") := (← liftCoreM <| realizeGlobalConstNoOverload
    (mkIdent (T.getId ++ `r))) | throwError "there is no function {T.getId}.r"
  let nm := (← getCurrNamespace) ++ nm.getId
  liftCoreM do
    let rows ← (Array.range k).mapM fun i => rowOf (mkConst (.str T' s!"r{i}"))
    addUnit nm k (mkConst (.str T' "r")) rows (readOrder o.getString)
  finish nm k (mkCIdent (.str T' "r")) n

end QED.Algebra.SparseUnit

end
