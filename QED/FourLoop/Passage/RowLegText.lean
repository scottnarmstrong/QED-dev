/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCore
public meta import Lean.Elab.Command

/-!
# The polynomials of a leg of the row, from a short text

The row on a leg is given by polynomials with integer coefficients, `LegData.U`. These numbers
follow from the system and from the first coefficients, by the recurrence of the differential
equation. The command `leg_polys` computes them and writes the definitions.

**Nothing has to be trusted here**, and no theorem depends on this computation. The kernel tests the
finished numbers with `finTest` and `farTest`: the residual of the row is computed exactly from
them and from the system. Other first coefficients of the text give another solution of the same
equation, which can also pass this test. The tests of the joints between the legs and of the
conditions at the ends compare the first coefficients with the other legs and with the data there.

`leg_polys F from cs "…"` defines `F.u0`, `F.u1`, … and the tree `F.U : ITree (Fn ℕ)`. Here `cs` is
the list of the stored columns of the system, all functions with one order. The text consists of
words.

* `C= R= Q= D= h= s=`: the numbers of the leg with these names in `LegData`, and `far=1` for the
  last leg, `far=0` for the others;
* `T= K= G=`: the number of the powers of the logarithm, the highest order, and the number of the
  guard bits of the recurrence;
* `a=… q=…`: for the last leg the exponents of the functions, separated by commas;
* `z=w,n,w,n,…`: the widths of the stored digits and their numbers;
* `b=i,j,…/m,m,…`: a block of functions which are computed together, and for each power of the
  logarithm the first order which is computed. The blocks stand in the order of the computation;
* `;j`: the function whose coefficients follow, and `t.k=x` the coefficient of `z ^ k` with the
  power `t` of the logarithm, in hexadecimal digits. These are the coefficients below the first
  computed order, and those at the orders where the recurrence has no unique solution.

**The recurrence.** The residual of the function `j` at the order `r` is the sum of
`u j t k * (k * A j (r - k) + B j (r - k))`, of `(t + 1) * u j (t + 1) k * A j (r - k)`, and of
`u p t k * M p j (r - k)` for the entries `M p j` of the system. In a block these equations at one
order are linear equations for the coefficients of this order. All numbers have `G` binary places
more than the stored ones. Quotients are rounded down, and the results to the nearest integer.
-/

public meta section

namespace QED.FourLoop.Passage.Leg.Text

open Lean Elab Command

/-- A polynomial with integer coefficients, the lowest power first. -/
abbrev Pol := Array Int

/-- The sum of two polynomials. -/
def Pol.plus (p q : Pol) : Pol :=
  (Array.range (max p.size q.size)).map fun i => p.getD i 0 + q.getD i 0

/-- A multiple of a polynomial. -/
def Pol.scale (c : Int) (p : Pol) : Pol := p.map (c * ·)

/-- The product of two polynomials. -/
def Pol.times (p q : Pol) : Pol := Id.run do
  if p.isEmpty || q.isEmpty then return #[]
  let mut r := Array.replicate (p.size + q.size - 1) (0 : Int)
  for i in [0:p.size] do
    for j in [0:q.size] do r := r.modify (i + j) (· + p[i]! * q[j]!)
  return r

/-- The number of the vanishing coefficients at the beginning. -/
def Pol.val (p : Pol) : Nat := (p.findIdx? (· != 0)).getD 1000000

/-- The value of the constant `c`. -/
def valOf (c : Name) : CoreM Expr := do
  match (← getEnv).find? c with
  | some (.defnInfo d) => return d.value
  | _ => throwError "{c} is not a definition with a value which can be read"

/-- A numeral. -/
partial def natOf (e : Expr) : CoreM Nat :=
  match e with
  | .lit (.natVal n) => return n
  | .mdata _ e => natOf e
  | .const c _ => do natOf (← valOf c)
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then natOf e.appFn!.appArg! else
    throwError "not a numeral: {e}"

/-- The members of a list. -/
partial def listOf (e : Expr) : CoreM (List Expr) :=
  match e with
  | .mdata _ e => listOf e
  | .letE _ _ v b _ => listOf (b.instantiate1 v)
  | .const c _ => do listOf (← valOf c)
  | _ => match e.getAppFnArgs with
    | (``List.nil, _) => return []
    | (``List.cons, #[_, a, l]) => return a :: (← listOf l)
    | _ => throwError "not a list"

/-- A column of the system: the leading coefficient, and the entries. -/
abbrev Column := Pol × Array (Nat × Pol)

/-- A polynomial from the lowest bits of `x`, and the rest. -/
def readPol (x : Nat) : Pol × Nat := Id.run do
  let n := x % 32
  let a := (x >>> 5) % 256
  let mut x := x >>> 13
  let mut p := #[]
  for _ in [0:n] do
    p := p.push ((x % 2 ^ a : Nat) - (2 ^ (a - 1) : Nat) : Int)
    x := x >>> a
  return (p, x)

/-- A stored column. -/
def readColumn (x : Nat) : Column := Id.run do
  let (e, x) := readPol x
  let n := x % 1024
  let mut x := x >>> 10
  let mut l := #[]
  for _ in [0:n] do
    let i := x % 1024
    let (p, y) := readPol (x >>> 10)
    l := l.push (i, p)
    x := y
  return (e, l)

/-- The words of a text. -/
def words (s : String) : List String :=
  (s.split Char.isWhitespace).toStringList.filter (· != "")

/-- A number in hexadecimal digits. -/
def hexOf (s : String) : Nat :=
  s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

/-- A number in hexadecimal digits with a sign. -/
def hexInt (s : String) : Int :=
  if s.startsWith "-" then -(hexOf (s.drop 1).toString : Int) else hexOf s

/-- Numbers separated by commas. -/
def nums (s : String) : Array Nat := ((s.splitOn ",").map String.toNat!).toArray

/-- The numbers of a leg, as in the text. -/
structure Input where
  /-- The numbers with names. -/
  val : Std.HashMap String Int := {}
  /-- The exponents of the functions. -/
  a : Array Nat := #[]
  /-- The exponents of the multipliers. -/
  q : Array Nat := #[]
  /-- The widths and the numbers of the digits. -/
  shape : Array Nat := #[]
  /-- The blocks, with the first computed orders. -/
  blocks : Array (Array Nat × Array Nat) := #[]
  /-- The given coefficients: function, power of the logarithm, order. -/
  given : Std.HashMap (Nat × Nat × Nat) Int := {}

/-- Reads the text of a leg. -/
def readInput (s : String) : CoreM Input := do
  let mut r : Input := {}
  let mut j := 0
  for w in words s do
    if w.startsWith ";" then j := (w.drop 1).toString.toNat! else
      let [x, y] := w.splitOn "=" | throwError "wrong word {w}"
      match x with
      | "a" => r := { r with a := nums y }
      | "q" => r := { r with q := nums y }
      | "z" => r := { r with shape := nums y }
      | "b" =>
        let [u, v] := y.splitOn "/" | throwError "wrong block {w}"
        r := { r with blocks := r.blocks.push (nums u, nums v) }
      | _ => match x.splitOn "." with
        | [t, k] => r := { r with given := r.given.insert (j, t.toNat!, k.toNat!) (hexInt y) }
        | _ => r := { r with val := r.val.insert x y.toInt! }
  return r

/-- The equations of the functions in the variable of the leg: for the function `j` the
polynomials `A j` and `B j`, and the entries `(p, v, M)` with the polynomial `z ^ v * M`. The common
power of `z` in the equation is removed, so `v` can be negative. -/
def equations (I : Input) (cols : Array Column) :
    CoreM (Array (Pol × Pol × Array (Nat × Int × Pol))) := do
  let v (x : String) : Int := I.val.getD x 0
  let far := v "far" == 1
  let D := (v "D").toNat
  let mut pw : Array Pol := #[#[1]]
  for _ in [0:D] do pw := pw.push (pw.back!.times #[v "C", v "R"])
  let g : Array Pol := (Array.range (D + 1)).map fun k =>
    if far then (Array.replicate (D - k) 0).push (v "Q" ^ k * v "R" ^ (D - k))
    else Pol.scale (v "Q" ^ (D - k)) pw[k]!
  let pol (i : Nat) (l : Pol) : CoreM Pol := do
    if D + 1 < i + l.size then throwError "the exponents are too small"
    return (Array.range l.size).foldl (fun r k => Pol.plus r (Pol.scale l[k]! g[i + k]!)) #[]
  let A : Int := if far then 1 else v "Q"
  let S : Pol := if far then #[v "h"] else #[0, v "h" * v "R"]
  let S' : Pol := if far then #[-v "h"] else S
  let a (j : Nat) := if far then I.a[j]! else 0
  let q (j : Nat) := if far then I.q[j]! else D + 1
  let mut r := #[]
  for (e, l) in cols, j in [0:cols.size] do
    let i := D + a j - q j
    let E ← pol i e
    let F ← pol i <| if far then
        (Array.range e.size).map fun (k : Nat) => ((q j : Int) - a j - k) * e[k]!
      else (Array.range (e.size - 1)).map fun k => ((k + 1 : Nat) : Int) * e[k + 1]!
    let P := Pol.scale (A * v "h") E
    let P' := Pol.plus (Pol.scale (A * (v "s" + v "h" * a j)) E) (Pol.times S F)
    let n := P.val
    if P'.val < n then throwError "the equation of the function {j} is not regular"
    let mut m := #[]
    for (p, c) in l do
      let M := Pol.times S' (← pol (D + a j + 1 - q p) c)
      let k := M.val
      if k < M.size then m := m.push (p, (k : Int) - n, M.extract k M.size)
    r := r.push (P.extract n P.size, P'.extract n P'.size, m)
  return r

/-- The solution of `A x = b`, rounded down, or nothing if there is no unique one. -/
def solve (A : Array (Array Int)) (b : Array Int) : Option (Array Int) := Id.run do
  let n := b.size
  let mut M : Array (Array Int) := (Array.range n).map fun i => A[i]!.push b[i]!
  let mut prev : Int := 1
  for k in [0:n] do
    let some p := (List.range n).find? fun i => k ≤ i && (M[i]!)[k]! != 0 | return none
    M := M.swapIfInBounds k p
    let r := M[k]!
    let d := r[k]!
    for i in [0:n] do
      if (i == k) == false then
        let f := (M[i]!)[k]!
        M := M.modify i fun (x : Array Int) => (Array.range (n + 1)).map fun c =>
          (d * x[c]! - f * r[c]!) / prev
    prev := d
  return some <| (Array.range n).map fun (i : Nat) =>
    let d : Int := (M[i]!)[i]!
    if 0 < d then (M[i]!)[n]! / d else -(M[i]!)[n]! / -d

/-- The coefficients of all functions with `G` further binary places: for each function and each
power of the logarithm the coefficients, from the order zero on. -/
def series (I : Input) (eq : Array (Pol × Pol × Array (Nat × Int × Pol))) :
    CoreM (Array (Array (Array Int))) := do
  let N := eq.size
  let T := (I.val.getD "T" 1).toNat
  let K := I.val.getD "K" 0
  let G := (I.val.getD "G" 0).toNat
  -- the further orders which are needed for the other functions
  let mut need := Array.replicate N (0 : Int)
  for (b, _) in I.blocks.reverse do
    let m := b.foldl (fun m j => max m need[j]!) 0
    for j in b do need := need.set! j m
    for j in b do
      for (p, v, _) in eq[j]!.2.2 do
        unless b.contains p do need := need.modify p (max · (m - v))
  let mut U : Array (Array (Array Int)) := Array.replicate N #[]
  for (b, first) in I.blocks do
    let L := (K + need[b[0]!]!).toNat + 1
    let given (j t n : Nat) : Int := I.given.getD (j, t, n) 0 * 2 ^ G
    let mut V : Array (Array (Array Int)) := b.map fun _ => Array.replicate T #[]
    -- the functions which are known
    let mut rhs : Array (Array (Array Int)) := #[]
    for j in b do
      let mut R := #[]
      for t in [0:T] do
        let mut r := Array.replicate L (0 : Int)
        for (p, v, M) in eq[j]!.2.2 do
          unless b.contains p do
            let u := (U[p]!)[t]!
            for y in M, s in [0:M.size] do
              let o := v + s
              for k in [(-o).toNat:min u.size ((L : Int) - o).toNat] do
                r := r.modify ((k : Int) + o).toNat (· + u[k]! * y)
        R := R.push r
      rhs := rhs.push R
    for n in [0:L] do
      for t' in [0:T] do
        let t := T - 1 - t'
        let mut x : Option (Array Int) := none
        if first.getD t 0 ≤ n then
          let mut A : Array (Array Int) := #[]
          let mut c : Array Int := #[]
          for j in b, i in [0:b.size] do
            let (P, P', M) := eq[j]!
            let mut r := ((rhs[i]!)[t]!)[n]!
            let u := (V[i]!)[t]!
            for s in [1:min n (max P.size P'.size - 1) + 1] do
              r := r + u[n - s]! * (((n - s : Nat) : Int) * P.getD s 0 + P'.getD s 0)
            if t + 1 < T then
              let w := (V[i]!)[t + 1]!
              for s in [0:min n (P.size - 1) + 1] do
                r := r + ((t + 1 : Nat) : Int) * w[n - s]! * P[s]!
            let mut l := (Array.replicate b.size (0 : Int)).set! i
              ((n : Int) * P.getD 0 0 + P'.getD 0 0)
            for (p, v, m) in M do
              if let some i' := b.idxOf? p then
                if v < 0 then throwError "the block of the function {j} is not regular"
                let v := v.toNat
                if v = 0 then l := l.modify i' (· + m[0]!)
                let w := (V[i']!)[t]!
                for s in [0:m.size] do
                  if 1 ≤ v + s && v + s ≤ n then r := r + w[n - v - s]! * m[s]!
            A := A.push l
            c := c.push (-r)
          x := solve A c
        for j in b, i in [0:b.size] do
          let y := match x with
            | some x => x[i]!
            | none => given j t n
          V := V.modify i fun V => V.modify t (·.push y)
    for j in b, i in [0:b.size] do U := U.set! j V[i]!
  return U

/-- The stored number of a function. -/
def pack (I : Input) (u : Array (Array Int)) : CoreM Nat := do
  let G := (I.val.getD "G" 0).toNat
  let h : Int := if G = 0 then 0 else 2 ^ (G - 1)
  let K := (I.val.getD "K" 0).toNat
  let mut x := 0
  let mut place := 0
  for l in u do
    let mut k := 0
    for i in [0:I.shape.size / 2] do
      let w := I.shape[2 * i]!
      let n := I.shape[2 * i + 1]!
      let mut y := 0
      for m' in [0:n] do
        let m := k + n - 1 - m'
        let c : Int := if m ≤ K then (l.getD m 0 + h) / 2 ^ G else 0
        let d := c + 2 ^ (w - 1) + 1
        if d < 0 || 2 ^ w ≤ d then throwError "a digit does not fit into {w} bits"
        y := y <<< w + d.toNat
      x := x + y <<< place
      place := place + w * n
      k := k + n
    if k ≤ K then throwError "there are only {k} digits"
  return x

/-- A definition whose value can be used in other files. There is no compiled code for it. -/
def addDef (n : Name) (t v : Expr) : CoreM Unit := do
  addDecl (.defnDecl
    { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
    (forceExpose := true)
  modifyEnv (addNoncomputable · n)

/-- The tree of the entries with the numbers from `a` to `b - 1`. -/
partial def treeE (t : Expr) (l : Array Expr) (a b : Nat) : Expr :=
  if b ≤ a + 1 then mkApp2 (mkConst ``ITree.leaf) t l[a]! else
    let m := (a + b) / 2
    mkApp4 (mkConst ``ITree.node) t (mkRawNatLit m) (treeE t l a m) (treeE t l m b)

/-- **The polynomials of a leg.** -/
elab "leg_polys " F:ident " from " cs:ident s:str : command => liftCoreM do
  let F := (← getCurrNamespace) ++ F.getId
  let I ← readInput s.getString
  let cols ← (← listOf (mkConst (← realizeGlobalConstNoOverload cs))).mapM fun e => do
    return readColumn (← natOf e)
  let U ← series I (← equations I cols.toArray)
  let nat := mkConst ``Nat
  let fn := mkApp (mkConst ``Fn) nat
  let far := I.val.getD "far" 0 == 1
  let D := (I.val.getD "D" 0).toNat
  let mut l := #[]
  for u in U, j in [0:U.size] do
    let n := F ++ .mkSimple s!"u{j}"
    addDef n fn <| mkAppN (mkConst ``Fn.mk) #[nat, mkRawNatLit (if far then I.a[j]! else 0),
      mkRawNatLit (if far then I.q[j]! else D + 1), mkApp (mkConst ``List.nil [.zero]) nat,
      mkRawNatLit 1, mkRawNatLit (← pack I u)]
    l := l.push (mkConst n)
  addDef (F ++ `U) (mkApp (mkConst ``ITree) fn) (treeE fn l 0 l.size)

end QED.FourLoop.Passage.Leg.Text

end
