/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedSigned
public import QED.FourLoop.LoopB.SolvedText
public import QED.FourLoop.LoopB.LabelHigher
public meta import QED.FourLoop.LoopB.SolvedText

/-!
# A solution from a part of its expressions

The commands of this file write the expressions of `GroupData`. The text has the expressions
of some open labels only. The others are computed from the relations, each of which has one label
that is not yet known. Nothing has to be trusted here: the tests of `SolvedGroup.lean` compare the
expressions with the relations.

The denominators are products of a constant and of powers of the linear factors `x`, `x - 1`,
`x + 1`, `x - 4`, `x + 4`, `4x + 1`, `4x - 1`, in this order.

* `solved_base T K D B h "…"`: the numbers of the columns. The text has those of the `K` columns of
  the certificates that are columns of the expressions, in their order; the others are the open
  labels `0, 1, …`. Between the two there is room for `D` further columns. The polynomials are
  stored by their values at `2 ^ B`, with digits below `2 ^ h`;
* `solved_trees T "…"`: expressions from the text. The words of the open label `j` are
  `;j e c a=p a=p …`: the powers `e = e₀,…,e₆` and the constant `c` of the denominator, and the
  numerators `p` in the columns `a`;
* `solved_next T V "…"`: the labels which the certificates `V.n` determine one after the other, for
  the names `n` of the text.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text.Solved

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage

/-! ### Polynomials by their values -/

/-- The linear factors `a + b x` of the denominators. -/
def linFactors : Array (ℤ × ℤ) := #[(0, 1), (-1, 1), (1, 1), (-4, 1), (4, 1), (1, 4), (-1, 4)]

/-- The coefficients of the polynomial with the value `v` at `2 ^ B`. -/
def digitsAt (B : ℕ) (v : ℤ) : Pol := Id.run do
  let X : ℤ := 2 ^ B
  let mut v := v
  let mut p : Pol := #[]
  while v != 0 do
    let r := v % X
    let r := if X ≤ 2 * r then r - X else r
    p := p.push r
    v := (v - r) / X
  return p

/-- The value of a polynomial at `2 ^ B`. -/
def valueAt (B : ℕ) (p : Pol) : ℤ := p.foldr (fun a v => v * 2 ^ B + a) 0

/-- The product of powers of the linear factors, as a value at `2 ^ B`. -/
def powersAt (B : ℕ) (e : Array ℕ) : ℤ :=
  (e.zip linFactors).foldl (fun v (k, a, b) => v * (a + b * 2 ^ B) ^ k) 1

/-- The product of powers of the linear factors has this degree. -/
def degOf (e : Array ℕ) : ℕ := e.foldl (· + ·) 0

/-- The values at `2 ^ B` of the positive and of the negative part. -/
def partsAt (B : ℕ) (p : Pol) : ℕ × ℕ :=
  ((valueAt B (p.map fun a => max a 0)).toNat, (valueAt B (p.map fun a => max (-a) 0)).toNat)

/-- The sum of the absolute values of the coefficients. -/
def sumAbs (p : Pol) : ℕ := p.foldl (fun s a => s + a.natAbs) 0

/-- An expression: the powers of the linear factors and the constant of its denominator, and the
values of its numerators in the columns, which increase. -/
structure Exp where
  /-- The powers of the linear factors. -/
  e : Array ℕ
  /-- The constant. -/
  c : ℤ
  /-- The columns and the numerators. -/
  l : Array (ℕ × ℤ)
  deriving Inhabited

/-! ### Terms -/

/-- A pair of numbers as a term. -/
def pairN (p : ℕ × ℕ) : Expr := pairE (mkConst ``Nat) (mkConst ``Nat) (natE p.1) (natE p.2)

/-- The tree of the entries `l` with the columns and the numbers. -/
partial def streeTerm (l : Array (ℕ × ℕ)) : Expr :=
  let f := fun i => #[natE l[i]!.1, natE l[i]!.2]
  let g := fun i => natE l[i]!.1
  let sub := fun i j => streeTerm (l.extract i j)
  match l.size with
  | 0 => mkConst ``STree.nil
  | 1 => mkAppN (mkConst ``STree.c1) (f 0)
  | 2 => mkAppN (mkConst ``STree.c2) (f 0 ++ f 1)
  | 4 => mkAppN (mkConst ``STree.c4) (f 0 ++ f 1 ++ f 2 ++ f 3)
  | n =>
    if n < 8 then
      let k := if 4 < n then 4 else 2
      mkApp4 (mkConst ``STree.two) (g 0) (g k) (sub 0 k) (sub k n)
    else
      let k := n / 4
      mkAppN (mkConst ``STree.four) #[g 0, g k, g (2 * k), g (3 * k), sub 0 k, sub k (2 * k),
        sub (2 * k) (3 * k), sub (3 * k) n]

/-- The expression with the entries `l`: the columns, which increase, and the numbers. -/
def sexpTerm (l : Array (ℕ × ℤ)) : Expr :=
  mkApp3 (mkConst ``SExp.mk) (streeTerm ((l.filter (0 ≤ ·.2)).map fun u => (u.1, u.2.toNat)))
    (streeTerm ((l.filter (·.2 < 0)).map fun u => (u.1, (-u.2).toNat)))
    (natE (l.foldl (fun m u => m ||| 1 <<< u.1) 0))

/-- The entries of a tree. -/
partial def streeRead (e : Expr) (l : Array (ℕ × ℕ)) : CoreM (Array (ℕ × ℕ)) := do
  let pairs (a : Array Expr) : CoreM (Array (ℕ × ℕ)) := do
    let a ← a.mapM fun e => natOf e
    return l ++ (Array.range (a.size / 2)).map fun i => (a[2 * i]!, a[2 * i + 1]!)
  match e.getAppFnArgs with
  | (``STree.nil, _) => return l
  | (``STree.c1, a) | (``STree.c2, a) | (``STree.c4, a) => pairs a
  | (``STree.two, #[_, _, a, b]) => streeRead b (← streeRead a l)
  | (``STree.four, #[_, _, _, _, a, b, c, d]) =>
    streeRead d (← streeRead c (← streeRead b (← streeRead a l)))
  | _ => throwError "not a tree"

/-- The entries of an expression, with increasing columns. -/
def sexpRead (e : Expr) : CoreM (Array (ℕ × ℤ)) := do
  let (``SExp.mk, #[p, n, _]) := e.getAppFnArgs | throwError "not an expression"
  let p ← streeRead p #[]
  let n ← streeRead n #[]
  return ((p.map fun u => (u.1, (u.2 : ℤ))) ++ n.map fun u => (u.1, -(u.2 : ℤ))).qsort
    fun a b => a.1 < b.1

/-- A table that is one number, as a function. -/
def digTerm (a : Array ℕ) : Expr :=
  mkApp (mkConst ``dig16) (natE (a.foldr (fun x v => v * 65536 + x) 0))

/-- The entries of a table that is one number. -/
def digRead (n : ℕ) (e : Expr) : CoreM (Array ℕ) := do
  let mut v ← natOf e.appArg!
  let mut a := #[]
  for _ in [0:n] do
    a := a.push (v % 65536)
    v := v / 65536
  return a

/-- The type of the functions of the numbers. -/
def natFun (t : Expr) : Expr := .forallE `n (mkConst ``Nat) t .default

/-- A table with any number of entries, as a function. -/
def tabTerm (F : Name) (t x : Expr) (a : Array Expr) : CoreM Expr := do
  let bs ← (Array.range ((a.size + 255) / 256)).mapM fun k => do
    blockTerm (F ++ .mkSimple s!"b{k}") t x (a.extract (256 * k) (256 * k + 256))
    return mkConst (F ++ .mkSimple s!"b{k}")
  tableFun F t x bs

/-! ### The numbers of the columns -/

/-- The name of a solution, and its numbers `K`, `N`, `m`, `B`, `h`. -/
def readBase (T : Ident) : CoreM (Name × Array ℕ) := do
  let b ← realizeGlobalConstNoOverload (mkIdentFrom T (T.getId ++ `sizes))
  return (b.getPrefix, ← (← listOf (mkConst b)).toArray.mapM fun e => natOf e)

/-- See the head of the file. -/
elab "solved_base " T:ident K:num D:num B:num h:num s:str : command => liftCoreM do
  let T := (← getCurrNamespace) ++ T.getId
  let K := K.getNat
  let low := (words s.getString).toArray.map String.toNat!
  let mut num : Array ℕ := Array.replicate K 0
  let mut back := low
  for (c, i) in low.zipIdx do num := num.set! c (i + 1)
  for i in [0:D.getNat] do back := back.push (K + i)
  for c in [0:K] do
    if num[c]! == 0 then
      back := back.push c
      num := num.set! c back.size
  if back.size != K + D.getNat then throwErrorAt s "a column occurs twice"
  let f := natFun (mkConst ``Nat)
  addDef (T ++ `col) f (digTerm (num.map (· - 1)))
  addDef (T ++ `back) f (digTerm back)
  addDef (T ++ `sizes) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
    (natsE [K, low.size + D.getNat, K - low.size, B.getNat, h.getNat])
  logInfo m!"{low.size} columns, {K - low.size} open labels"

/-! ### The expressions -/

/-- Writes the expression of the open label `j`. -/
def writeExp (T : Name) (B j : ℕ) (e : Array ℕ) (c : ℤ) (l : Array (ℕ × Pol)) : CoreM Unit := do
  addDef (T ++ .mkSimple s!"e{j}") (mkConst ``SExp) (sexpTerm (l.map fun (a, p) =>
    (a, valueAt B p)))
  let d := l.foldl (fun d u => max d u.2.size) 1
  let s := l.foldl (fun s u => s + sumAbs u.2) 0
  let (p, n) := if 0 ≤ c then (c.toNat, 0) else (0, (-c).toNat)
  addDef (T ++ .mkSimple s!"i{j}") (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
    (natsE (e.toList ++ [p, n, d, s]))

/-- The powers and the constant of the denominator of the open label `j`, the number of the digits
of its polynomials and the sum of all coefficients. -/
def readInfo (T : Name) (j : ℕ) : CoreM (Array ℕ × ℤ × ℕ × ℕ) := do
  let a ← (← listOf (mkConst (T ++ .mkSimple s!"i{j}"))).toArray.mapM fun e => natOf e
  return (a.extract 0 7, (a[7]! : ℤ) - a[8]!, a[9]!, a[10]!)

/-- The expression of the open label `j`. -/
def readExp (T : Name) (j : ℕ) : CoreM Exp := do
  let (e, c, _) ← readInfo T j
  return ⟨e, c, ← sexpRead (← valOf (T ++ .mkSimple s!"e{j}"))⟩

/-- See the head of the file. -/
elab "solved_trees " T:ident s:str : command => liftCoreM do
  let (T, z) ← readBase T
  let mut k := 0
  for e in entriesText [s.getString] do
    let #[a] := e | throwErrorAt s "wrong words"
    if a.size < 3 then throwErrorAt s "an expression is too short"
    let l ← (a.extract 3 a.size).mapM (pairOf "=")
    for i in [1:l.size] do
      if l[i]!.1 ≤ l[i - 1]!.1 then throwErrorAt s "the columns of {a[0]!} do not increase"
    writeExp T z[3]! a[0]!.toNat! ((a[1]!.splitOn ",").toArray.map String.toNat!) a[2]!.toInt! l
    k := k + 1
  logInfo m!"{k} expressions"

/-- A relation: its columns, in the numbers of the solution, with their coefficients. -/
structure Rel where
  /-- The columns and the polynomials. -/
  l : Array (ℕ × Pol)
  /-- The numbers `W`, `H`, `D`, `S`, `E` of the box of the multipliers. -/
  P : Array ℕ
  /-- The order in `d - 4`. -/
  t : ℕ
  /-- The list of the certificate as a term. -/
  v : Expr
  deriving Inhabited

/-- The relation of the certificate `V.n`; `W S D H` are the numbers of the box. -/
def readRel (V : Name) (box col : Array ℕ) (n : String) : CoreM Rel := do
  let c := V ++ .mkSimple n
  let e ← valOf c
  let q := mkConst c
  let (s, t, v, k) ← match e.getAppFnArgs with
    | (``SysCert.mk, #[_, _, _]) => pure (e, 0, mkApp (mkConst ``SysCert.v) q, 1)
    | (``OrdCert.mk, #[n, k, s]) => do
      pure (s, ← natOf k, mkApp (mkConst ``SysCert.v) (mkApp (mkConst ``OrdCert.c) q),
        (← natOf n) + 1)
    | _ => throwError "{c} is not a certificate"
  let s ← if s.isConst then valOf s.constName! else pure s
  let (``SysCert.mk, #[_, l, _]) := s.getAppFnArgs | throwError "{c} is not a certificate"
  let l ← (← listOf l).toArray.mapM fun b => do
    let (``Prod.mk, #[_, _, a, g]) := b.getAppFnArgs | throwError "wrong entry in {c}"
    let g := (← natOf g) >>> (64 + box[0]! * box[1]! * t)
    let mut p : Pol := #[]
    for i in [0:box[2]!] do
      p := p.push (((g >>> (box[0]! * i)) % 2 ^ box[3]! : ℕ) - 2 ^ (box[3]! - 1) : ℤ)
    while p.back? == some 0 do p := p.pop
    return (col[← natOf a]!, p)
  return ⟨l, #[box[0]!, box[3]!, box[2]!, box[1]!, k], t, v⟩

/-- The numbers `W S D H` of the box of the shared tables. -/
def readBox (V : Name) : CoreM (Array ℕ) := do
  let e ← valOf V
  let mut b := e.getAppArgs[0]!
  if b.isConst then b ← valOf b.constName!
  let (``Box.mk, a) := b.getAppFnArgs | throwError "the box of {V} is not given by its numbers"
  return #[← natOf a[0]!, ← natOf a[3]!, ← natOf a[2]!, ← natOf a[1]!]

/-- The names of a text, where `p3-5` stands for `p3 p4 p5`. -/
def relNames (s : String) : List String :=
  (words s).flatMap fun w => match w.splitOn "-" with
    | [a, b] =>
      let k := (a.drop 1).toString.toNat!
      (List.range (b.toNat! + 1 - k)).map fun i => s!"{(a.take 1).toString}{k + i}"
    | _ => [w]

/-- The powers and the constant of a common multiple of the denominators. -/
def commonDen (l : Array (Array ℕ × ℤ)) : Array ℕ × ℕ :=
  l.foldl (fun (e, c) (e', c') => (e.zipWith max e', Nat.lcm c c'.natAbs))
    (Array.replicate 7 0, 1)

/-- See the head of the file. -/
elab "solved_next " T:ident V:ident s:str : command => liftCoreM do
  let (T, z) ← readBase T
  let V ← realizeGlobalConstNoOverload V
  let (N, B) := (z[1]!, z[3]!)
  let col ← digRead z[0]! (← valOf (T ++ `col))
  let box ← readBox V
  let mut known : Std.HashMap ℕ Exp := {}
  let ns := relNames s.getString
  for n in ns do
    let r ← readRel V box col n
    let mut new : Option (ℕ × Pol) := none
    for (a, p) in r.l do
      if N ≤ a && !known.contains (a - N) then
        if (← getEnv).contains (T ++ .mkSimple s!"e{a - N}") then
          known := known.insert (a - N) (← readExp T (a - N))
        else
          if new.isSome then throwErrorAt s "the certificate {n} has two unknown labels"
          new := some (a - N, p)
    let some (j, q) := new | throwErrorAt s "the certificate {n} has no unknown label"
    let us := r.l.filter fun u => N ≤ u.1 && u.1 != N + j
    let (e, c) := commonDen (us.map fun u => let x := known[u.1 - N]!; (x.e, x.c))
    -- the sum of the known terms, with the common denominator
    let mut acc : Array ℤ := Array.replicate N 0
    let lam := powersAt B e * c
    for (a, p) in r.l do
      if a < N then acc := acc.modify a (· - valueAt B p * lam)
      else if a != N + j then
        let x := known[a - N]!
        let k := -(valueAt B p * powersAt B (e.zipWith (· - ·) x.e) * ((c : ℤ) / x.c))
        for (b, y) in x.l do acc := acc.modify b (· + k * y)
    let mut l : Array (ℕ × ℤ) := #[]
    for a in [0:N] do if acc[a]! != 0 then l := l.push (a, acc[a]!)
    -- the denominator, and the factors that cancel
    let mut e := e
    let mut ρ := valueAt B q
    for i in [0:7] do
      let f := let (a, b) := linFactors[i]!; a + b * 2 ^ B
      while ρ % f == 0 do
        ρ := ρ / f
        e := e.modify i (· + 1)
      while 0 < e[i]! && l.all (·.2 % f == 0) do
        l := l.map fun u => (u.1, u.2 / f)
        e := e.modify i (· - 1)
    if 2 ^ (B - 1) ≤ ρ.natAbs then
      unless l.all (·.2 % ρ == 0) do throwErrorAt s "{n}: a denominator has another factor"
      l := l.map fun u => (u.1, u.2 / ρ)
      ρ := 1
    let d := ρ * c
    let ps := l.map fun u => (u.1, digitsAt B u.2)
    let g := ps.foldl (fun g u => u.2.foldl (fun g a => Nat.gcd g a.natAbs) g) d.natAbs
    let ps := ps.map fun u => (u.1, u.2.map (· / (g : ℤ)))
    writeExp T B j e (d / g) ps
    known := known.insert j ⟨e, d / g, l.map fun u => (u.1, u.2 / (g : ℤ))⟩
  logInfo m!"{ns.length} expressions"

end QED.FourLoop.LoopB.NumberB.Text.Solved
