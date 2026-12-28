/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelSystem
public import QED.FourLoop.LoopB.RowTable
public meta import QED.FourLoop.LoopB.RowTable
public import QED.DimReg.GaussCert.MoveText
public meta import QED.DimReg.GaussCert.MoveText
public meta import QED.Algebra.RowCert.LabelCore
public import QED.Algebra.RowCert.LabelSet
public meta import QED.FourLoop.LoopB.Slopes

/-!
# The tables of the certificates of a system, from a short text

The commands of this file compute definitions. Nothing has to be trusted here: the tests of
`LabelSystem.lean` compare the definitions with the statement.

A text consists of words. A multiplier `a,b,c` is `a + b x + c x²`, and missing numbers are zero.
The rows of a certificate are written as follows.
* A word `s:` gives the seed `s` in hexadecimal digits, and each word `ij=p` or `mk=p` after it is
  the relation with the loop momentum `i` and the vector `j`, or the move `k` of the table of moves,
  with the multiplier `p` at this seed.
* A word `nk=p` is the null combination `k` with the multiplier `p`.
* In `system_rows` a word `ij` or `mk` without `=p` is a row whose multiplier is computed.

The commands are these.
* `system_tables V N P c mv labels r t₁ t₂ …`: the shared tables `V : SysTab`, with the box `P`,
  given by the numbers `W H D S`, and the bound `2 ^ c` for the coefficients of the null
  combinations. Here `labels` is the number with the labels of the functions, 60 bits for each, the
  first label in the lowest bits, or a list; the first `N` functions have a derivative, and `mv` is
  the table of moves. The text `r` has a word of three digits for each relation: family, loop
  momentum, and the vector which is differentiated. The definitions `tᵢ : String` have the null
  combinations, each as a word `;n` with the number `n` of its labels, and the rows whose sum it
  is, with the opposite sign and without the common integer factor.
* `system_nulls V n t`: the certificates `V.n<k>` of the null combinations of the text `t`, which
  have the numbers `k = n, n + 1, …`, and their list `V.ns<n>`.
* `system_rows V s` or `system_rows V t₁ t₂ …`: a certificate, whose text is `s`, or the definitions
  `tᵢ : String` one after the other, cut between two words. The first word is `d<i>` for the
  derivative of the function `i`, `f<i>` for the function `i`, or `r<i>` for a relation with the
  number `i`; the definition is `V.d<i>`, `V.f<i>` or `V.r<i>`. The second word is the common
  factor. Then there are words `j=p` for the functions of the combination, the word `;`, and the
  rows. After a second word `;` there can be the labels with a remainder, in hexadecimal digits.
* `label_set S l`: the search tree `S` of the labels in the text `l`, in hexadecimal digits.

**Computed multipliers.** The combination of a certificate has to vanish for each label which has
not the value zero: at `d = 4`, and, for a label without a remainder, also in the first order in
`d - 4`. If all multipliers in such an equation are known except one, this one is a quotient of
polynomials. So `system_rows` finds the multipliers which are missing in the text, one after the
other (`solveRows`). The equations of the first order are used only if the text has a second word
`;`, because then the labels with a remainder are known. The command stops with an error if a
multiplier is not determined, if a division has a remainder, if an equation does not hold, or if a
multiplier does not fit into the box.

This computation is **not trusted**, and no theorem depends on it. It only writes the numbers of the
table `V.r<i>.R`, the same ones as from a text with all multipliers. The kernel tests the finished
table with `SysCert.Ok`: `SysRows.rowsOk` and `SysRows.blocksOk` for the rows and blocks, and
`SysRows.labelsOk`, which adds up the coefficients of every label. A wrong multiplier is refused
there.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families

/-! ### Reading and writing of terms -/

/-- `ByLabel.RN`, the distance of the numbers of the labels of two templates. -/
def rn : ℕ := 29847458893032750101

/-- The value of the constant `c`. -/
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

/-- The entries of a table, in the order of the numbers. The number of blocks is `2 ^ d`. -/
partial def tableOf (d : ℕ) (e : Expr) : CoreM (Array Expr) := do
  let rec pairs (k : ℕ) (e : Expr) (a : Array Expr) : Array Expr :=
    match k with
    | 0 => a.push e
    | k + 1 => pairs k e.appArg! (pairs k e.appFn!.appArg! a)
  let rec blocks (d : ℕ) (e : Expr) : Array (Option Expr) :=
    match e.getAppFnArgs with
    | (``BT.lf, #[_, b]) => #[some b]
    | (``BT.nd, #[_, l, r]) => blocks (d - 1) l ++ blocks (d - 1) r
    | _ => Array.replicate (2 ^ d) none
  let mut a := #[]
  for b in blocks d e do if let some b := b then a := pairs 8 b a
  return a

/-- A list of natural numbers. -/
def natsE (l : List ℕ) : Expr := listE (mkConst ``Nat) (l.map natE)

/-- The definition `n` with the value `v`, as a term. -/
def defE (n : Name) (t v : Expr) : CoreM Expr := do addDef n t v; return mkConst n

/-- **A table** with the default entry `x`, in blocks of 256 entries. The first result is the
table, the second one a block of default entries, and the third one the depth. -/
def tableE (t x : Expr) (a : Array Expr) : Expr × Expr × ℕ := Id.run do
  let pr (u a b : Expr) := mkApp3 (mkConst ``Pr.mk) u a b
  let mut a := a
  while a.size % 256 != 0 do a := a.push x
  let mut u := t
  let mut e := x
  for _ in [0:8] do
    let b := a
    let u' := u
    a := (Array.range (b.size / 2)).map fun i => pr u' b[2 * i]! b[2 * i + 1]!
    e := pr u e e
    u := mkApp (mkConst ``Pr) u
  let bl := a
  let d := Nat.clog 2 bl.size
  let rec go : ℕ → ℕ → Expr
    | 0, i => if h : i < bl.size then mkApp2 (mkConst ``BT.lf) t bl[i] else
      mkApp (mkConst ``BT.nil) t
    | d + 1, i => if bl.size ≤ i then mkApp (mkConst ``BT.nil) t else
      mkApp3 (mkConst ``BT.nd) t (go d i) (go d (i + 2 ^ d))
  return (go d 0, e, d)

/-- The type of a table with entries of the type `t`, and the type of its blocks. -/
def tableT (t : Expr) : Expr × Expr :=
  (mkApp (mkConst ``BT) t, mkApp (mkConst ``B32) (mkApp (mkConst ``B8) t))

/-! ### The terms of the templates -/

/-- A term of a template: the constructor of `ByLabel.Term`, the shift of the label, the bits of the
digits which are added or subtracted, with their factors, and two numbers. -/
structure Tpl where
  /-- The constructor. -/
  k : Name
  /-- The shift of the label. -/
  s : ℤ
  /-- The first number, or the bit of the digit. -/
  a : ℕ := 0
  /-- The second number. -/
  b : ℕ := 0
  /-- The digits which are added. -/
  p : List (ℕ × ℕ) := []
  /-- The digits which are subtracted. -/
  q : List (ℕ × ℕ) := []
  deriving Inhabited

/-- The word of a coefficient. -/
def word (u : ℤ × ℤ × ℤ) : ℤ := u.1 * 2 ^ 32 + u.2.1 * 65536 + u.2.2

/-- The entry for a term of a relation of integration by parts. -/
def ofTm (m : Tm) : Tpl :=
  let s := (m.s : ℤ) - 16 ^ 14
  let pos (f : ℤ × ℤ × ℤ → ℤ) := m.l.filterMap fun u =>
    if 0 < f u.2 then some (4 * u.1, (f u.2).toNat) else none
  if m.c.2 == (0, 0) && m.l.all fun u => u.2.2 == (0, 0) then
    let g : Tpl := ⟨``Term.ga, s, m.c.1.toNat, (-m.c.1).toNat, pos (·.1), pos (-·.1)⟩
    match m.l with
    | [] => if 0 ≤ m.c.1 then ⟨``Term.sp, s, m.c.1.toNat, 0, [], []⟩ else
      ⟨``Term.sn, s, (-m.c.1).toNat, 0, [], []⟩
    | [u] => if m.c.1 == -6 * u.2.1 then
        ⟨if 0 < u.2.1 then ``Term.dp else ``Term.dn, s, 4 * u.1, u.2.1.natAbs, [], []⟩ else g
    | _ => g
  else ⟨``Term.gw, s, ((zeroW : ℤ) + word m.c).toNat, 0, pos word, pos (-word ·)⟩

/-- The entries for the terms of a move, from the value of the type `Terms`. -/
partial def ofTerms (e : Expr) : CoreM (List Tpl) := do
  match e.getAppFnArgs with
  | (``QED.Algebra.RowCert.Terms.lin, #[s, a, r]) =>
    let s ← natOf s
    let a ← natOf a
    let l ← ofTerms r
    if a = zeroW then return l
    if a % 2 ^ 32 != zeroW % 2 ^ 32 then return ⟨``Term.gw, -(s : ℤ), a, 0, [], []⟩ :: l
    if zeroW < a then return ⟨``Term.cp, -(s : ℤ), (a - zeroW) >>> 32, 0, [], []⟩ :: l
    return ⟨``Term.cn, -(s : ℤ), (zeroW - a) >>> 32, 0, [], []⟩ :: l
  | _ => return []

/-- A leaf of a table of moves: its number in the table, the numbers `F`, `C` and `G` of its change,
and the arguments of `Leaf.mk`. -/
structure Lf where
  /-- The number in the table. -/
  n : ℕ
  /-- The number `MoveMap.F`. -/
  F : ℕ
  /-- The number `MoveMap.C`. -/
  C : ℕ
  /-- The list `MoveMap.G`. -/
  G : List (ℕ × ℕ × ℕ)
  /-- The arguments of `Leaf.mk`. -/
  l : Array Expr

/-- The leaves of the table with the value `e`. -/
partial def leavesOf (e : Expr) : CoreM (List Lf) := do
  match e.getAppFnArgs with
  | (``MTab.nd, #[l, r]) =>
    let l ← leavesOf l
    let r ← leavesOf r
    return l.map (fun u => { u with n := 2 * u.n }) ++ r.map fun u => { u with n := 2 * u.n + 1 }
  | (``MTab.mp, #[M]) =>
    let a := M.getAppArgs
    let G ← (← listOf a[3]!).mapM fun u => do
      let v := u.getAppArgs
      let w := v[3]!.getAppArgs
      return (← natOf v[2]!, ← natOf w[2]!, ← natOf w[3]!)
    let F ← natOf a[1]!
    let C ← natOf a[2]!
    return (go a[5]!).map fun u => ⟨u.1, F, C, G, u.2⟩
  | _ => return []
where
  /-- The leaves of one change. -/
  go (e : Expr) : List (ℕ × Array Expr) :=
    match e.getAppFnArgs with
    | (``LTab.leaf, #[l]) => [(0, l.getAppArgs)]
    | (``LTab.nd, #[l, r]) => (go l).map (fun u => (2 * u.1, u.2)) ++
        (go r).map fun u => (2 * u.1 + 1, u.2)
    | _ => []

/-- The entries for a leaf: the label itself, and the terms of the image. -/
def Lf.terms (u : Lf) : CoreM (List Tpl) := do
  let l ← ofTerms (mkApp3 (mkConst ``QED.Algebra.RowCert.Terms.lin) u.l[2]! u.l[4]! u.l[6]!)
  return ⟨``Term.sp, (u.F : ℤ) - 16 ^ 14, ((← natOf u.l[3]!) - zeroW) >>> 32, 0, [], []⟩ :: l

/-- A polynomial in the mass with integer coefficients, the lowest power first. -/
abbrev Pol := Array ℤ

/-- The sum of `p` and `c x^k q`. -/
def addTo (p : Pol) (c : ℤ) (k : ℕ) (q : Pol) : Pol := Id.run do
  let mut p := p
  while p.size < q.size + k do p := p.push 0
  for i in [0:q.size] do p := p.modify (i + k) (· + c * q[i]!)
  return p

/-- The digit at the bit `b`. -/
def digit (κ b : ℕ) : ℤ := (((κ >>> b) % 16 : ℕ) : ℤ)

/-- The coefficient `a + b x + c (d - 4)` of the term at the seed `κ`: the numbers `a`, `b`, `c`. -/
def Tpl.coef (t : Tpl) (κ : ℕ) : ℤ × ℤ × ℤ :=
  let ev (l : List (ℕ × ℕ)) := (l.map fun u => (u.2 : ℤ) * digit κ u.1).sum
  if t.k == ``Term.cp || t.k == ``Term.sp then (t.a, 0, 0) else
  if t.k == ``Term.cn || t.k == ``Term.sn then (-t.a, 0, 0) else
  if t.k == ``Term.dp then (t.b * (digit κ t.a - 6), 0, 0) else
  if t.k == ``Term.dn then (-t.b * (digit κ t.a - 6), 0, 0) else
  if t.k == ``Term.ga then (t.a - t.b + ev t.p - ev t.q, 0, 0) else
    let w := (t.a + ev t.p - ev t.q).toNat
    (((w >>> 32 : ℕ) : ℤ) - 2 ^ 30, ((w % 65536 : ℕ) : ℤ) - 32768,
      (((w >>> 16) % 65536 : ℕ) : ℤ) - 32768)

/-- The label of the term is the image of the seed and not the seed. -/
def Tpl.img (t : Tpl) : Bool := t.k == ``Term.cp || t.k == ``Term.cn || t.k == ``Term.gw

/-- The digits of a word as a term. -/
def digsE (l : List (ℕ × ℕ)) : Expr :=
  l.foldr (fun u r => mkApp3 (mkConst ``Digs.cons) (natE u.1) (natE u.2) r) (mkConst ``Digs.nil)

/-- The number for the shift `s` in the template `o`. -/
def shiftN (s : ℤ) (o : ℕ) : ℕ := (s + ((2 ^ 20 - o) * rn : ℕ)).toNat

/-- The entry of the template `o` as a term. -/
def Tpl.expr (t : Tpl) (o : ℕ) : Expr :=
  let d := natE (shiftN t.s o)
  let c := mkConst t.k
  if t.k == ``Term.ga then mkAppN c #[d, digsE t.p, digsE t.q, natE t.a, natE t.b] else
  if t.k == ``Term.gw then mkAppN c #[d, natE t.a, digsE t.p, digsE t.q] else
  if t.k == ``Term.dp || t.k == ``Term.dn then mkAppN c #[d, natE t.a, natE t.b] else
    mkAppN c #[d, natE t.a]

/-- The box `W`, `H`, `D`, `S`. -/
structure Dims where
  /-- The bits of a slot. -/
  W : ℕ
  /-- The bits of a coefficient of a multiplier. -/
  H : ℕ
  /-- The number of powers in a multiplier. -/
  D : ℕ
  /-- The number of slots. -/
  S : ℕ

/-- The entry for the label `L` with the coefficient `p + p' (d - 4)` in the block with the template
`o`, and its weight. -/
def blockE (B : Dims) (L : ℕ) (p p' : Pol) (o tag : ℕ) : Expr × ℕ :=
  let v (f : ℤ → ℕ) : ℕ := Id.run do
    let mut r := 0
    for i in [0:p.size] do r := r + f p[i]! <<< (B.W * i)
    for i in [0:p'.size] do r := r + f p'[i]! <<< (B.W * (B.S + i))
    return r
  let q (f : ℤ → ℕ) : ℕ := (p.map f).sum + (p'.map f).sum
  let neg (a : ℤ) := (-a).toNat
  (mkAppN (mkConst ``Term.bk) #[natE (shiftN L o), natE (v Int.toNat * 2 ^ 64 + tag),
    natE (q Int.toNat), natE (v neg * 2 ^ 64 + tag + 1), natE (q neg)],
    1 + (q Int.toNat + q neg) / 4096)

/-! ### The shared tables -/

/-- The words of a text. -/
def words (s : String) : List String := (s.splitToList Char.isWhitespace).filter (· != "")

/-- A number in hexadecimal digits. -/
def hexOf (w : String) : ℕ := w.toList.foldl (fun n c => 16 * n +
  (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

/-- The next pseudorandom number. -/
def next (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- The derivative of the label `κ` in the mass: labels and coefficients, as in `slopeSide`. -/
def slope (κ : ℕ) : List (ℕ × Option ℤ) :=
  (κ, none) :: (((loops.getD (κ / 16 ^ 14) []).filter fun h => κ / 16 ^ h % 16 != 6).map fun h =>
    (κ + 16 ^ h, some (6 - ((κ / 16 ^ h % 16 : ℕ) : ℤ))))

/-- A polynomial in the mass, from the text of its coefficients. -/
def polyOf (w : String) : Pol :=
  ((w.splitOn ",").map fun a => if a == "" then 0 else a.toInt!).toArray

/-- The value of a definition of the type `String`. -/
def textOf (c : Name) : CoreM String := do
  match (← valOf c) with
  | .lit (.strVal s) => return s
  | _ => throwError "{c} is not a text"

/-- A row of a text: the key of the template, the seed, its image, and the multiplier. The key is
`2 r` for a relation, `2 k + 1` for a move, and `(k, true)` for the null combination `k`. -/
structure RowT where
  /-- The key. -/
  key : ℕ × Bool
  /-- The seed. -/
  κ : ℕ := 0
  /-- The image of the seed. -/
  im : ℕ := 0
  /-- The multiplier. -/
  p : Pol := #[]
  /-- The value of the multiplier at a power of two, if this is used instead of `p`. -/
  v : ℤ := 0
  /-- The multiplier is written in the text. -/
  given : Bool := true
  deriving Inhabited

/-- The rows of a list of words. The function `val` gives the value of a multiplier from its text;
without it the coefficients are read. -/
def rowsOf (mv : Std.HashMap ℕ Lf) (ws : List String) (val : Option (String → ℤ) := none) :
    CoreM (Array RowT) := do
  let mut rows := #[]
  let mut seed := 0
  for w in ws do
    if w.endsWith ":" then seed := hexOf (w.dropEnd 1).toString else
      let (r, p, v, given) ← match w.splitOn "=" with
        | [r, p] => match val with
          | some f => pure (r, #[], f p, true)
          | none => pure (r, polyOf p, 0, true)
        | [r] => pure (r, #[], 0, false)
        | _ => throwError "wrong word {w}"
      if r.startsWith "n" then
        if !given then throwError "the combination {w} has no multiplier"
        rows := rows.push { key := ((r.drop 1).toString.toNat!, true), p, v }
      else if r.startsWith "m" then
        let r := (r.drop 1).toString.toNat!
        let some u := mv[r]? | throwError "no move {r}"
        let κ := seed % 16 ^ 14
        let im := u.G.foldl (fun n g => n + (((κ &&& g.1) <<< g.2.1) >>> g.2.2)) u.C - 16 ^ 14
        rows := rows.push { key := (2 * r + 1, false), κ, im, p, v, given }
      else
        let r := r.toNat!
        rows := rows.push { key := (2 * (8 * (5 * (r / 10) + r % 10) + seed / 16 ^ 14), false),
                            κ := seed, im := seed, p, v, given }
  return rows

/-- The parts of a text of null combinations: the number after the semicolon, and the words. -/
def parts (ws : List String) : List (ℕ × List String) :=
  ((ws.foldl (fun l w => if w.startsWith ";" then ((w.drop 1).toString.toNat!, []) :: l else
    match l with
    | [] => []
    | (n, u) :: l => (n, w :: u) :: l) []).map fun u => (u.1, u.2.reverse)).reverse

/-- The label belongs to a sector whose integrals vanish. -/
def isZero (L : ℕ) : Bool :=
  let m := (L + 4803839602528529) &&& 1080873293068142728
  (masks.getD (m >>> 56) []).any fun z => m &&& z == 0

/-- The moves of a table by their numbers. -/
def moveMap (mv : Name) : CoreM (Std.HashMap ℕ Lf) := do
  return (← leavesOf (← valOf mv)).foldl (fun m u => m.insert u.n u) {}

/-- The labels in a number, 60 bits for each. No label is zero. -/
def unpack (X : ℕ) : Array ℕ :=
  (Array.range ((X.log2 + 60) / 60)).map fun i => (X >>> (60 * i)) % 2 ^ 60

/-- See the head of the file. -/
elab "system_tables " v:ident N:num W:num H:num D:num S:num c:num mv:ident ls:ident r:str
    ns:(ppSpace ident)* : command => do
  let V := (← getCurrNamespace) ++ v.getId
  let mvN ← liftCoreM <| realizeGlobalConstNoOverload mv
  let lsN ← liftCoreM <| realizeGlobalConstNoOverload ls
  liftCoreM do
    let B : Dims := ⟨W.getNat, H.getNat, D.getNat, S.getNat⟩
    let labs ← if (← getConstInfo lsN).type.isConstOf ``Nat then
        unpack <$> natOf (mkConst lsN) else
      (← listOf (mkConst lsN)).toArray.mapM fun e => natOf e
    -- the relations, then the moves, then the blocks
    let mut src : Array (List Tpl → ℕ → Expr) := #[]
    let mut ts : Array (List Tpl) := #[]
    let mut key : Std.HashMap ℕ ℕ := {}
    for w in words r.getString do
      let [k, i, j] := w.toList.map fun c => c.toNat - 48 | throwErrorAt r "wrong word {w}"
      let l := (tplOf (Fin.ofNat 8 k) true (5 * i + j)).2.2.map ofTm
      let isD (t : Tpl) := t.k == ``Term.dp || t.k == ``Term.dn
      let c := (l.filter (!isD ·)).length
      let ds := (List.range 14).filterMap fun a =>
        let n := (l.filter fun t => isD t && t.a == 4 * a).length
        if n = 0 then none else some (4 * a, n)
      key := key.insert (2 * (8 * (5 * i + j) + k)) ts.size
      ts := ts.push l
      src := src.push fun _ q => mkAppN (mkConst ``Src.ip)
        #[natE (8 * (5 * i + j) + k), natE q, natE l.length, natE c, digsE ds]
    let mvs ← leavesOf (← valOf mvN)
    for u in mvs.toArray.qsort fun a b => a.n < b.n do
      key := key.insert (2 * u.n + 1) ts.size
      ts := ts.push (← u.terms)
      src := src.push fun l q => mkApp3 (mkConst ``Src.mv) (natE u.n) (natE q) (natE l.length)
    let nR := ts.size
    let mut rnd := 4711
    let mut T : Array Expr := #[]
    let mut Ls : Array Expr := #[]
    for (l, o) in ts.zipIdx do
      Ls := Ls.push (src[o]! l T.size)
      T := T ++ (l.map fun t => t.expr o).toArray
    -- the null combinations
    let mvM := mvs.foldl (fun m u => m.insert u.n u) ({} : Std.HashMap ℕ Lf)
    let mut nulls : Array (List (ℕ × Pol × Pol)) := #[]
    let mut gs : Array ℕ := #[]
    for n in ns do
      for (len, ws) in parts (words (← textOf (← realizeGlobalConstNoOverload n))) do
        let mut lab : Std.HashMap ℕ (Pol × Pol) := {}
        for u in ← rowsOf mvM ws do
          if u.key.2 then
            for (L, p, p') in nulls[u.key.1]! do
              let (q, q') := lab.getD L (#[], #[])
              lab := lab.erase L
              let mut q := q
              let mut q' := q'
              for (a, i) in u.p.zipIdx do
                if a != 0 then
                  q := addTo q a i p
                  q' := addTo q' a i p'
              lab := lab.insert L (q, q')
          else
            if !u.given then throwErrorAt n "a relation has no multiplier"
            let some o := key[u.key.1]? | throwErrorAt n "a relation has no template"
            for t in ts[o]! do
              let (a, b, c) := t.coef u.κ
              if a = 0 ∧ b = 0 ∧ c = 0 then continue
              let L := (((if t.img then u.im else u.κ : ℕ) : ℤ) + t.s).toNat
              let (q, q') := lab.getD L (#[], #[])
              lab := lab.erase L
              lab := lab.insert L (addTo (addTo q a 0 u.p) b 1 u.p, addTo q' c 0 u.p)
        let nz (p : Pol) := p.any (· != 0)
        let l := (lab.toArray.filter fun (L, p, p') => (nz p || nz p') && !isZero L).qsort
          fun a b => a.1 < b.1
        let g : ℕ := l.foldl (fun g (_, p, p') => (p ++ p').foldl (fun g a => g.gcd a.natAbs) g) 0
        if g = 0 then throwErrorAt n "the combination {nulls.size} is zero"
        if l.size != len then
          throwErrorAt n "the combination {nulls.size} has {l.size} labels and not {len}"
        let dv (p : Pol) : Pol := p.map fun a => -a / g
        gs := gs.push g
        nulls := nulls.push (l.toList.map fun (L, p, p') => (L, dv p, dv p'))
    -- the blocks
    let slopes := (labs.toList.take N.getNat).map fun κ => (slope κ).map fun (L, a) =>
      (L, (a.elim #[] fun a => #[a] : Pol), (#[] : Pol))
    let bl := (labs.toList.map fun κ => [(κ, (#[1] : Pol), (#[] : Pol))]) ++ slopes ++ [[]] ++
      nulls.toList
    let mut mx := 0
    let mut o := nR
    for b in bl do
      let mut w := 0
      let q := T.size
      for (κ, p, p') in b do
        rnd := next rnd
        let (e, a) := blockE B κ p p' o (rnd / 2)
        T := T.push e
        w := w + a
        mx := (p ++ p').foldl (fun m a => max m a.natAbs) mx
        for p in [p, p'] do
          for i in [B.S + 1 - B.D:p.size] do
            if p[i]! != 0 then
              throwError "block {o - nR}, label {κ}: the coefficient {p} has a too large power"
      Ls := Ls.push (mkAppN (mkConst ``Src.bk) #[natE (o - nR), natE q, natE b.length, natE w])
      o := o + 1
    if 2 ^ c.getNat ≤ mx then throwErrorAt c "a coefficient of a combination is {mx}"
    let M := ((List.range (2 * B.S)).map fun k =>
      if B.D + k % B.S ≤ B.S then (2 ^ c.getNat - 1) <<< (B.W * k) else 0).sum
    let (T', dT, d) := tableE (mkConst ``ByLabel.Term) (mkConst ``ByLabel.Term.none) T
    if 12 < d then throwError "there are too many terms: {T.size}"
    -- the table of terms has always the depth 12
    let T' := (List.range (12 - d)).foldl (fun e _ => mkApp3 (mkConst ``BT.nd)
      (mkConst ``ByLabel.Term) e (mkApp (mkConst ``BT.nil) (mkConst ``ByLabel.Term))) T'
    let (L', dL, dS) := tableE (mkConst ``Src) (mkConst ``Src.nil) Ls
    let (tT, tB) := tableT (mkConst ``ByLabel.Term)
    let (tL, tC) := tableT (mkConst ``Src)
    let P ← defE (V ++ `box) (mkConst ``QED.Algebra.RowCert.Box) (mkAppN (mkConst ``Box.mk)
      #[natE B.W, natE B.H, natE B.D, natE B.S, natE 2])
    addDef V (mkConst ``SysTab) (mkAppN (mkConst ``SysTab.mk) #[P, natE c.getNat, natE M,
      mkConst mvN, ← defE (V ++ `T) tT T', ← defE (V ++ `dT) tB dT, ← defE (V ++ `L) tL L',
      ← defE (V ++ `dL) tC dL, natE dS, natE T.size, natE nR, natE (o - nR), natE Ls.size])
    addDef (V ++ `sizes) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
      (natsE [labs.size, N.getNat, nulls.size])
    addDef (V ++ `factors) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (natsE gs.toList)
    let nl := (nulls.map List.length).foldl (· + ·) 0
    logInfo m!"{nR} templates, {o - nR} blocks, {T.size} terms, {nulls.size} null combinations \
      with {nl} terms, largest coefficient {mx}"

/-! ### The rows -/

/-- The number for the polynomial with the value `v` at `2 ^ W`, for the tag zero. -/
def valN (B : Dims) (v : ℤ) : ℕ :=
  let half : ℕ := ((List.range B.D).map fun i => 2 ^ (B.H - 1) * 2 ^ (B.W * i)).sum
  (v + (half : ℤ)).toNat <<< 64

/-- The numbers of blocks with their multipliers, given by their values at `2 ^ W`, as a term. -/
def valsE (B : Dims) (l : List (ℕ × ℤ)) : Expr :=
  let n := mkConst ``Nat
  listE (prodE n n) (l.map fun u => pairE n n (natE u.1) (natE (valN B u.2)))

/-- The entry of the table of terms: is the label an image, the shift, the digit and the weight. -/
def readTerm (e : Expr) : CoreM (Bool × ℕ × Option ℕ × ℕ) := do
  let f := e.getAppFn.constName?.getD .anonymous
  let a := e.getAppArgs
  if a.isEmpty then return (false, 0, none, 0)
  let d ← natOf a[0]!
  if f == ``Term.bk then return (false, d, none, 1 + ((← natOf a[2]!) + (← natOf a[4]!)) / 4096)
  if f == ``Term.dp || f == ``Term.dn then return (false, d, some (← natOf a[1]!), 1)
  return (f == ``Term.cp || f == ``Term.cn || f == ``Term.gw, d, none, 1)

/-- A term of a template, prepared for many seeds. A polynomial in the mass is stored as its value
at `2 ^ w`, see `Ctx.w`. The coefficient at the seed `κ` is `a + b (d - 4)`, plus `x n` for each
pair `(i, x)` of `l`, where `n` is the digit of `κ` at the bit `i`. -/
structure TermC where
  /-- The number of the term in the table. -/
  q : ℕ
  /-- The label is the image of the seed plus the shift, and not the seed plus the shift. -/
  img : Bool
  /-- The shift, plus `2 ^ 62`. -/
  sh : ℕ
  /-- The bit of the digit `n`, if the weight is `|n - 6|`. -/
  dg : Option ℕ
  /-- The weight in the other cases. -/
  wt : ℕ
  /-- The constant part. -/
  a : ℤ
  /-- The factor of `d - 4`. -/
  b : ℤ
  /-- The digits with their factors. -/
  l : List (ℕ × ℤ)
  /-- A coefficient which is not of this form. -/
  g : Option Tpl
  deriving Inhabited

/-- What the rows need of the shared tables. -/
structure Ctx where
  /-- The box. -/
  B : Dims
  /-- The terms. -/
  T : Array (Bool × ℕ × Option ℕ × ℕ)
  /-- The entries of the table of terms. -/
  E : Array Expr
  /-- The first term and the number of terms of each template. -/
  ts : Array (ℕ × ℕ)
  /-- The templates of the relations and moves. -/
  key : Std.HashMap ℕ ℕ
  /-- The moves. -/
  mv : Std.HashMap ℕ Lf
  /-- The template of the first block. -/
  nR : ℕ
  /-- The number of the functions, and of those with a derivative. -/
  K : ℕ
  /-- The number of the functions with a derivative. -/
  N : ℕ
  /-- The polynomials are stored as values at `2 ^ w`. -/
  w : ℕ
  /-- The terms of each template. They are prepared when they are needed. -/
  tc : Array (Thunk (Array TermC))

/-- The value of a polynomial at `2 ^ w`. -/
def packPol (w : ℕ) (p : Pol) : ℤ := p.foldr (fun a v => v * 2 ^ w + a) 0

/-- The number of a literal. -/
def litOf (e : Expr) : ℕ :=
  match e with
  | .lit (.natVal n) => n
  | _ => panic! "not a literal"

/-- The digits of a word, from the term. -/
partial def digsOf (e : Expr) : List (ℕ × ℕ) :=
  match e.getAppFnArgs with
  | (``Digs.cons, #[b, x, r]) => (litOf b, litOf x) :: digsOf r
  | _ => []

/-- The term with the entry `e` and the number `q` in the table, for the template `o`. -/
def termC (B : Dims) (w o q : ℕ) (e : Expr) (r : Bool × ℕ × Option ℕ × ℕ) : TermC := Id.run do
  let f := e.getAppFn.constName?.getD .anonymous
  let x := e.getAppArgs
  let (img, d, dg, wt) := r
  let t : TermC := { q, img, sh := d + o * rn + 2 ^ 62 - 2 ^ 20 * rn, dg, wt, a := 0, b := 0,
                     l := [], g := none }
  if f == ``Term.bk then
    let v := litOf x[1]! >>> 64
    let v' := litOf x[3]! >>> 64
    let dig (u k : ℕ) : ℤ := ((u >>> (B.W * k)) % 2 ^ B.W : ℕ)
    let val (i : ℕ) := if v = 0 && v' = 0 then 0 else
      packPol w ((Array.range B.S).map fun k => dig v (i + k) - dig v' (i + k))
    return { t with a := val 0, b := val B.S }
  if f == ``Term.ga then
    return { t with a := (litOf x[3]! : ℤ) - (litOf x[4]! : ℤ),
                    l := (digsOf x[1]!).map (fun u => (u.1, (u.2 : ℤ))) ++
                      (digsOf x[2]!).map fun u => (u.1, -(u.2 : ℤ)) }
  if f == ``Term.gw then
    let g : Tpl := ⟨f, 0, litOf x[1]!, 0, digsOf x[2]!, digsOf x[3]!⟩
    if g.p.isEmpty && g.q.isEmpty then
      let (a, b, c) := g.coef 0
      return { t with a := a + b * 2 ^ w, b := c }
    return { t with g := some g }
  let y : ℤ := litOf x[1]!
  if f == ``Term.dp || f == ``Term.dn then
    let c : ℤ := litOf x[2]!
    let c := if f == ``Term.dp then c else -c
    return { t with a := -6 * c, l := [(y.toNat, c)] }
  return { t with a := if f == ``Term.cp || f == ``Term.sp then y else -y }

/-- The coefficient at the seed `κ`, with the values of polynomials at `2 ^ w`. -/
def TermC.coef (w : ℕ) (t : TermC) (κ : ℕ) : ℤ × ℤ :=
  match t.g with
  | some g => let (a, b, c) := g.coef κ; (a + b * 2 ^ w, c)
  | none => match t.l with
    | [] => (t.a, t.b)
    | [(i, x)] => (t.a + x * ((κ >>> i) % 16 : ℕ), t.b)
    | l => (l.foldl (fun s u => s + u.2 * ((κ >>> u.1) % 16 : ℕ)) t.a, t.b)

/-- The shared tables `V` as data. -/
def readTab (V : Name) : CoreM Ctx := do
  let tab := (← valOf V).getAppArgs
  let b ← (← valOf tab[0]!.constName!).getAppArgs.mapM fun e => natOf e
  let nO ← natOf tab[12]!
  let E ← tableOf 12 (← valOf tab[4]!.constName!)
  let T ← E.mapM readTerm
  let L ← tableOf (← natOf tab[8]!) (← valOf tab[6]!.constName!)
  let mut key : Std.HashMap ℕ ℕ := {}
  let mut ts : Array (ℕ × ℕ) := #[]
  for (e, o) in L.zipIdx do
    if o < nO then
      let a := e.getAppArgs
      ts := ts.push (← natOf a[1]!, ← natOf a[2]!)
      if e.isAppOf ``Src.ip then key := key.insert (2 * (← natOf a[0]!)) o
      if e.isAppOf ``Src.mv then key := key.insert (2 * (← natOf a[0]!) + 1) o
  let [K, N, _] ← (← listOf (mkConst (V ++ `sizes))).mapM fun e => natOf e
    | throwError "the table {V} has no sizes"
  let B : Dims := ⟨b[0]!, b[1]!, b[2]!, b[3]!⟩
  let w := B.W
  let tc := ts.zipIdx.map fun ((q, k), o) => Thunk.mk fun _ =>
    (Array.range k).map fun m => termC B w o (q + m) E[q + m]! T[q + m]!
  return { B, T, E, ts, key, mv := ← moveMap tab[3]!.constName!, nR := ← natOf tab[10]!, K, N, w,
           tc }

/-- The shared tables which were read last, with their name. -/
initialize lastTab : EnvExtension (Option (Name × Ctx)) ← registerEnvExtension (pure none)

/-- The shared tables `V` as data. They are read once for all commands of a file. -/
def tabOf (V : Name) : CoreM Ctx := do
  if let some (V', C) := lastTab.getState (← getEnv) then
    if V' == V then return C
  let C ← readTab V
  modifyEnv (lastTab.setState · (some (V, C)))
  return C

/-! ### The certificates -/

/-- The labels of a certificate, with the places of their terms, and the equations for the
multipliers which are missing in the text. The label with the number `i` has the equation `2 i` at
`d = 4`, and the equation `2 i + 1` of the first order in `d - 4`. -/
structure Places where
  /-- The number of a label. All labels are increased by `2 ^ 62`. -/
  num : Std.HashMap ℕ ℕ := {}
  /-- The labels. -/
  labs : Array ℕ := #[]
  /-- The label has the value zero. -/
  zer : Array Bool := #[]
  /-- The places of a label. -/
  pl : Array (Array ℕ) := #[]
  /-- The sum of all weights. -/
  W : ℕ := 0
  /-- The known part of an equation. -/
  sum : Array ℤ := #[]
  /-- The rows with a missing multiplier in an equation, with their coefficients. -/
  occ : Array (Array (ℕ × ℤ)) := #[]
  /-- The number of the multipliers which are not yet known. -/
  cnt : Array ℕ := #[]
  /-- For each row the equations with its multiplier. -/
  eqs : Array (Array (ℕ × ℤ)) := #[]

/-- The places of the rows, which are given by their templates and data. With `solve = true` also
the equations are made. The first order is left out for the labels with `free L = true`. -/
def placesOf (C : Ctx) (rows : Array (ℕ × RowT)) (solve : Bool) (free : ℕ → Bool) :
    Places := Id.run do
  let mut num : Std.HashMap ℕ ℕ := {}
  let mut labs : Array ℕ := #[]
  let mut zer : Array Bool := #[]
  let mut fr : Array Bool := #[]
  let mut pl : Array (Array ℕ) := #[]
  let mut last : Array ℕ := #[]
  let mut W := 0
  let mut sum : Array ℤ := #[]
  let mut occ : Array (Array (ℕ × ℤ)) := #[]
  let mut cnt : Array ℕ := #[]
  let mut eqs : Array (Array (ℕ × ℤ)) := #[]
  let mut j := 0
  for (o, u) in rows do
    let κ := u.κ
    let v := u.v
    let mut e : Array (ℕ × ℤ) := #[]
    j := j + 1
    for t in C.tc[o]!.get do
      let wt := match t.dg with
        | none => t.wt
        | some b => let n := (κ >>> b) % 16; (n - 6) + (6 - n)
      if wt = 0 then continue
      W := W + wt
      let L := (if t.img then u.im else κ) + t.sh
      let i := num.getD L labs.size
      if i = labs.size then
        num := num.insert L i
        labs := labs.push L
        zer := zer.push (isZero (L - 2 ^ 62))
        pl := pl.push #[]
        last := last.push 0
        if solve then
          fr := fr.push (free (L - 2 ^ 62))
          sum := (sum.push 0).push 0
          occ := (occ.push #[]).push #[]
          cnt := (cnt.push 0).push 0
      pl := pl.modify i (·.push (j * 2 ^ 20 + t.q))
      if solve && !zer[i]! then
        let (a, b) := t.coef C.w κ
        let b := if fr[i]! then 0 else b
        if u.given then
          if a != 0 then sum := sum.modify (2 * i) (· + a * v)
          if b != 0 then sum := sum.modify (2 * i + 1) (· + b * v)
        else if last[i]! = j then
          -- a second term of the row with this label
          e := e.map fun (k, x) =>
            (k, if k = 2 * i then x + a else if k = 2 * i + 1 then x + b else x)
        else
          last := last.set! i j
          e := (e.push (2 * i, a)).push (2 * i + 1, b)
    if solve then
      if !u.given then
        e := e.filter (·.2 != 0)
        for (k, a) in e do
          occ := occ.modify k (·.push (j - 1, a))
          cnt := cnt.modify k (· + 1)
      eqs := eqs.push e
  return { num, labs, zer, pl, W, sum, occ, cnt, eqs }

/-- **The multipliers which are missing in the text.** For each label which has not the value zero
there is the equation at `d = 4`, and perhaps also the one of the first order in `d - 4`. An
equation with one unknown multiplier gives this multiplier. In the end all equations are checked.
Nothing is trusted here, see the head of the file. -/
def solveRows (P : Places) (rows : Array (ℕ × RowT)) : CoreM (Array (ℕ × RowT)) := do
  let name (k : ℕ) := String.ofList (Nat.toDigits 16 (P.labs[k / 2]! - 2 ^ 62))
  let mut us := rows
  let mut known := rows.map (·.2.given)
  let mut sum := P.sum
  let mut cnt := P.cnt
  let mut open_ := (known.filter (!·)).size
  let mut queue := (Array.range cnt.size).filter fun k => cnt[k]! = 1
  while !queue.isEmpty do
    let k := queue.back!
    queue := queue.pop
    if cnt[k]! != 1 then continue
    let some (j, a) := P.occ[k]!.find? fun (j, _) => !known[j]! | throwError "no unknown row"
    let v := -sum[k]!
    if v % a != 0 then
      throwError "row {j}: the multiplier from the label {name k} is not a polynomial"
    let v := v / a
    us := us.modify j fun (o, u) => (o, { u with v, given := true })
    known := known.set! j true
    open_ := open_ - 1
    for (i, b) in P.eqs[j]! do
      sum := sum.modify i (· + b * v)
      cnt := cnt.modify i (· - 1)
      if cnt[i]! = 1 then queue := queue.push i
  if open_ != 0 then
    let some j := known.findIdx? (!·) | throwError "no unknown row"
    throwError "{open_} multipliers are not determined, the first one in the row {j}"
  for (v, k) in sum.zipIdx do
    if v != 0 then
      throwError "the equation of the label {name k} in the order {k % 2} does not hold"
  return us

/-- The data of a certificate, as a term of the type `SysRows`, with the parts as definitions below
the name `F`. The own blocks have the numbers and multipliers `own`, the first with the multiplier
`g₀`, and `us` has the other rows. Missing multipliers are computed. Here `rest` has the labels with
a remainder of the first order in `d - 4`; if it is not given, then the equations of the first order
are not used. The second result has the numbers of rows, places, labels and computed multipliers. -/
def rowsE (C : Ctx) (F : Name) (own : List (ℕ × ℤ)) (us : Array RowT) (rnd : ℕ)
    (rest : Option (List ℕ) := none) : CoreM (Expr × ℕ × ℕ × ℕ × ℕ) := do
  let B := C.B
  let f₀ := C.K + C.N + 1
  let mut rows : Array (ℕ × RowT) := #[]
  let mut w : List (ℕ × ℤ) := []
  for u in us do
    if u.key.2 then
      if !u.given then throwError "a combination has no multiplier"
      w := (f₀ + u.key.1, u.v) :: w
    else
      let some o := C.key[u.key.1]? | throwError "a relation has no template"
      rows := rows.push (o, u)
  w := w.reverse
  let n := rows.size
  let m := (us.filter (!·.given)).size
  for (k, v) in own ++ w do
    rows := rows.push (C.nR + k, { key := (0, true), v })
  let N := rows.size
  let rs : Std.HashSet ℕ := (rest.getD []).foldl (fun h L => h.insert L) {}
  let P := placesOf C rows (m != 0) fun L => rest.isNone || rs.contains L
  if m != 0 then rows ← solveRows P rows
  -- a multiplier with the value `v` has the number `v + half`, whose digits are below `2 ^ H`
  let ones : ℕ := ((List.range B.D).map fun i => 2 ^ (B.W * i)).sum
  let half : ℕ := 2 ^ (B.H - 1) * ones
  let full : ℕ := (2 ^ B.H - 1) * ones
  let comp := 2 ^ 64 * (2 ^ (2 * B.W * B.S) - half) + 2 ^ 25
  -- the table of rows
  let mut rnd := rnd
  let mut R : Array Expr := #[]
  let rw := mkConst ``ByLabel.Row
  for (o, u) in rows do
    let x : ℤ := u.v + (half : ℤ)
    if x < 0 || x.toNat &&& full != x.toNat then
      throwError "the multiplier with the value {u.v} does not fit into the box"
    rnd := next rnd
    let K := natE (u.κ + o * rn)
    R := R.push (mkApp4 (mkConst ``ByLabel.Row.mk) (natE u.κ) K
      (if u.im = u.κ then K else natE (u.im + o * rn))
      (natE (x.toNat <<< 64 + rnd % 2 ^ 24 + comp)))
  let z := natE 0
  let (R', dR, d) := tableE rw (mkApp4 (mkConst ``ByLabel.Row.mk) z z z z) R
  let (tR, tB) := tableT rw
  -- the lists of the labels
  let la := (Array.range P.labs.size).qsort fun a b => P.labs[a]! < P.labs[b]!
  let mut nd : Array Expr := #[]
  let mut places := 0
  for i in la do
    let mut x := (N + 1) * 2 ^ 20
    let mut p := 0
    let mut e := 0
    for q in P.pl[i]!.reverse do
      p := p + (x - q - 1) * 2 ^ (44 * e)
      x := q
      e := e + 1
    places := places + e
    let k := if P.zer[i]! then ``Labs.zer else ``Labs.cons
    nd := nd.push (mkApp3 (mkConst k) (natE (P.labs[i]! + 2 ^ 20 * rn - 2 ^ 62)) (natE e) (natE p))
  let mut ls : List Expr := []
  let tL := mkConst ``Labs
  for k in [0:(nd.size + 63) / 64] do
    let l := (nd.extract (64 * k) (64 * k + 64)).foldr (fun f r => mkApp f r) (mkConst ``Labs.nil)
    ls := (← defE (F ++ .mkSimple s!"l{k}") tL l) :: ls
  let g₀ := (own.head?.map (·.2)).getD 0
  let r := mkAppN (mkConst ``SysRows.mk) #[natE (valN B g₀), valsE B w,
    ← defE (F ++ `R) tR R', ← defE (F ++ `dR) tB dR, natE d, natE n, natE N, natE P.W,
    natE (2 ^ 20 * rn - 1), natE (P.labs[la.back!]! + 2 ^ 20 * rn - 2 ^ 62),
    ← defE (F ++ `ls) (mkApp (mkConst ``List [.zero]) tL) (listE tL ls.reverse)]
  return (r, n, places, la.size, m)

/-- See the head of the file. -/
elab "system_nulls " v:ident n:num t:ident : command => liftCoreM do
  let V ← realizeGlobalConstNoOverload v
  let C ← tabOf V
  let f₀ := C.K + C.N + 1
  let gs := (← listOf (mkConst (V ++ `factors))).toArray
  let mut ns : List Expr := []
  let mut s := (0, 0)
  let ps := parts (words (← textOf (← realizeGlobalConstNoOverload t)))
  for ((_, ws), i) in ps.zipIdx n.getNat do
    let F := V ++ .mkSimple s!"n{i}"
    let us ← rowsOf C.mv ws (some fun p => packPol C.w (polyOf p))
    if us.any (!·.given) then throwErrorAt n "a relation has no multiplier"
    -- the multiplier of the combination is the common integer factor of the sum of the rows
    let some g := gs[i]? | throwErrorAt n "there is no combination {i}"
    let g : ℤ := ← natOf g
    let (r, a, b, _, _) ← rowsE C F [(f₀ + i, g)] us (99991 * (f₀ + i + 1))
    s := (s.1 + a, s.2 + b)
    ns := (← defE F (mkConst ``SysRows) r) :: ns
  let tr := mkConst ``SysRows
  addDef (V ++ .mkSimple s!"ns{n.getNat}") (mkApp (mkConst ``List [.zero]) tr) (listE tr ns.reverse)
  logInfo m!"{ns.length} null combinations, {s.1} rows, {s.2} places"

/-- **The certificate** from the words of its text, see the head of the file. The function `val`
gives the value at `2 ^ w` of a multiplier from its text. -/
def certOf (v : Ident) (ws : List String) (val : ℕ → String → ℤ) : CoreM Unit := do
  let V ← realizeGlobalConstNoOverload v
  let C ← tabOf V
  let (h, t) := (ws.takeWhile (· != ";"), (ws.dropWhile (· != ";")).drop 1)
  let b :: q :: fs := h | throwErrorAt v "no own block"
  let i := (b.drop 1).toString.toNat!
  let k := if b.startsWith "d" then C.K + i else if b.startsWith "f" then i else C.K + C.N
  let fs ← fs.mapM fun w => do
    let [j, p] := w.splitOn "=" | throwErrorAt v "wrong word {w}"
    return (j.toNat!, val C.w p)
  let F := V ++ .mkSimple b
  let own := (k, val C.w q) :: fs
  let rest := (t.dropWhile (· != ";")).drop 1
  let us ← rowsOf C.mv (t.takeWhile (· != ";")) (some (val C.w))
  let (r, n, places, l, m) ← rowsE C F own us (7919 * (k + 1))
    (if t.contains ";" then some (rest.map hexOf) else none)
  addDef F (mkConst ``SysCert) (mkApp3 (mkConst ``SysCert.mk) (natE k) (valsE C.B fs) r)
  logInfo m!"{b}: {n} rows, {fs.length} functions, {places} places, {l} labels\
    {if m = 0 then "" else s!", {m} multipliers computed"}"

/-- See the head of the file. -/
elab "system_rows " v:ident s:(ppSpace str)? ns:(ppSpace ident)* : command => liftCoreM do
  let ts ← ns.toList.mapM fun n => do textOf (← realizeGlobalConstNoOverload n)
  certOf v (((s.elim [] fun s => [s.getString]) ++ ts).flatMap words) fun w p =>
    packPol w (polyOf p)

/-- See the head of the file. -/
elab "label_set " s:ident l:str : command => liftCoreM do
  let a := ((words l.getString).map hexOf).toArray.qsort (· < ·)
  let rec go : ℕ → ℕ → ℕ → Expr
    | 0, _, _ => mkConst ``LabSet.nil
    | k + 1, i, j => if j ≤ i then mkConst ``LabSet.nil else
      let m := (i + j) / 2
      mkApp3 (mkConst ``LabSet.node) (go k i m) (natE a[m]!) (go k (m + 1) j)
  addDef ((← getCurrNamespace) ++ s.getId) (mkConst ``LabSet) (go a.size 0 a.size)

end QED.FourLoop.LoopB.NumberB.Text
