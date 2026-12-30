/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Lean
public meta import Lean

/-!
# Loader of the tables of relations

The commands of this file read rows of relations and moves from a text, compute the sums at the
labels, and give the declarations to the kernel.
Nothing has to be trusted here: every statement is a theorem that the kernel checks.

* `next_row_table T "…"`: the table `T.RT` of the rows of the text and of the closing rows (what is left
  at the labels), the theorem `T.CERT : Right T.RT`, the file `T.FI`, and the theorems
  `T.EN : Ends T.FI …` and `T.EV : FileEnds T.FI …` about its closing rows; those of vanishing
  sectors are the last ones;
* `next_closing_table J x [T, …]`: the table with the number `x`, beginning with 1, of the closing rows
  of the files `T`, …, with what is left at its labels, without those of vanishing sectors;
* `next_closing_ties J x [T, …]`: the theorems `J.SR.T : SameR T.FI J.FI …`: the closing rows of the
  files are repeated in the table.
* `next_joined_tables N [T, …] [J, …]`: the theorem `N.joined`: the files with the tables of their
  closing rows are one certificate; the records of the table number `x` from `N.totals[x]` on
  remain.

Each table has a common denominator of its own, the least one for its records from the text or from
the files: `T.DN`. The numerators of a closing row are the constants `T.NU.c`; the tables of closing
rows use them too.

The text: one item in each line, the first word says what it is.
* `J a b …`: the labels where a new table of closing rows begins;
* `S n c`: a check that finds a wrong text in its own file and not only when the files are joined.
  There are `n` labels outside the vanishing sectors with a closing row, `n` in decimal digits, and
  `c` is the sum of these labels in the form of the tables;
* `P …`: a change of the momenta, see `readChange`;
* `R r s f n k g u w d x`: `n` rows for the relation `r = 20 host + 5 i + j` in the sector `s`,
  number `f` of the family, lowest order `k`; `g` is not used, because the loader finds itself how
  many multipliers stand side by side in the record; `u` has the powers, 14 digits of 4 bits for
  each row; `d` the denominators of the rows; `x` for each order
  the numerators of all rows, with the numbers of bits in `w` (0: no term of this order);
* `M m a,b,… f n k g u w d x`: `n` rows for the change number `m` with the numerators `a,b,…`; the
  digits of `u` are the powers plus 6. The expansion of the numerators may have more than 1,000
  terms; the loader then takes the form of `LongMoveSegments`.
Large numbers are written with the 64 characters from `0` to `o`, lowest digit first.
-/
public meta section

open Lean Elab Command

namespace NextTableText

/-- The names and sizes which all functions need. -/
class Ctx where
  /-- the namespace of the table -/
  tab : Name
  /-- the namespace of the library for this size of the coefficients -/
  lib : Name
  /-- the namespace of all other constants of the library -/
  base : Name
  /-- is it a constant of `lib`? -/
  own : String → Bool
  /-- the namespace of the relations and hosts -/
  hst : Name
  /-- the namespace of the lists of vanishing sectors -/
  zer : Name
  /-- bits for a coefficient -/
  W : Nat
  /-- number of orders -/
  E : Nat
  /-- `Σ_{k < E - k0} 2^(W k)` for each `k0` -/
  units : Array Nat
section
variable [Ctx]
open Ctx

/-! ### Numbers in the text -/
/-- the masks for `4096` characters: `48` in each byte; for each step the lower half of the digits
-/
def masks : Nat × Array Nat := Id.run do
  let rep := fun (w n : Nat) => (2 ^ (w * n) - 1) / (2 ^ w - 1)
  return (48 * rep 8 4096, (Array.range 12).map fun i => (2 ^ (6 * 2 ^ i) - 1) * rep (16 * 2 ^ i) (2048 / 2 ^ i))
/-- the bytes from `a` to `b - 1` as a number -/
partial def bytesN (s : ByteArray) (a b : Nat) : Nat :=
  if b - a == 8 then (s.extract a b).toUInt64LE!.toNat
  else if b - a < 8 then (List.range (b - a)).foldl (fun r i => r + (s.get! (a + i)).toNat <<< (8 * i)) 0
  else let h := (b - a + 15) / 16 * 8; bytesN s a (a + h) ||| bytesN s (a + h) b <<< (8 * h)
/-- the number of a word -/
partial def num (mk : Nat × Array Nat) (s : ByteArray) (a b : Nat) : Nat := Id.run do
  let l := b - a
  if l > 4096 then return num mk s a (a + 4096) ||| num mk s (a + 4096) b <<< 24576
  let mut x := bytesN s a b - mk.1 >>> (8 * (4096 - l)); let mut i := 0
  while 2 ^ i < l do
    let c := 6 * 2 ^ i; let m := mk.2[i]!; x := (x &&& m) ||| ((x >>> (2 * 2 ^ i)) &&& (m <<< c)); i := i + 1
  return x
/-- The number that a word of the text writes. -/
def numW (mk : Nat × Array Nat) (w : String) : Nat := let s := w.toUTF8; num mk s 0 s.size

/-! ### Declarations -/
/-- A raw natural number literal as an expression. -/
def nl (n : Nat) : Expr := mkRawNatLit n
/-- The constant with the name `n`, without universe levels, as an expression. -/
def cn (n : Name) : Expr := mkConst n
/-- the name of a constant of the library -/
def lN (s : String) : Name := .str (if own s then lib else base) s
/-- a constant of the library -/
def lb (s : String) : Expr := cn (lN s)
/-- a constant in the namespace of a constant of the library -/
def lS (s x : String) : Expr := cn (.str (lN s) x)
/-- A constant in the namespace of the relations and hosts. -/
def ho (s : String) : Expr := cn (.str hst s)
/-- The name `s` in the namespace of the table. -/
def tn (s : String) : Name := .str tab s
/-- The name of the constant number `i` of the family `s` of the table. -/
def tI (s : String) (i : Nat) : Name := .num (tn s) i
/-- The name of the constant with the two numbers `k` and `p` of the family `s` of the table. -/
def tP (s : String) (k p : Nat) : Name := .num (.num (tn s) k) p
/-- adds a declaration; `ex`: also other files see the value of the definition -/
def add (d : Declaration) (ex : Bool := false) : CoreM Unit := do
  addDecl d (forceExpose := ex)
/-- Adds a definition; `ex` as in `add`. -/
def df (nm : Name) (ty v : Expr) (ex : Bool := false) : CoreM Unit :=
  add (.defnDecl { name := nm, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }) ex
/-- Adds a theorem; the kernel checks its proof. -/
def thm (nm : Name) (ty v : Expr) : CoreM Unit := add <| .thmDecl { name := nm, levelParams := [], type := ty, value := v }
/-- Is the depth `k` of a tree one whose nodes are constants? A deeper node is an expression which
is used at its places without a name. This keeps the number of constants small, and with it the time
to import a table. -/
def named (k : Nat) : Bool := k ≤ 8
/-- a node of a tree of definitions: a constant, or the expression itself -/
def nodeD (k : Nat) (nm : Name) (ty v : Expr) (ex : Bool := false) : CoreM Expr := do
  if named k then df nm ty v ex; return cn nm else return v
/-- a node of a tree of proofs: a theorem, or the proof itself -/
def nodeT (k : Nat) (nm : Name) (ty v : Expr) : CoreM Expr := do
  if named k then thm nm ty v; return cn nm else return v
/-- The type `Nat` as an expression. -/
def natE := cn `Nat
/-- The type `Bool` as an expression. -/
def boolE := cn `Bool
/-- The constant `true` as an expression. -/
def btrue := cn `Bool.true
/-- `Eq.refl b` for an expression `b` of type `Bool`. -/
def rfB (b : Expr) : Expr := mkApp2 (mkConst `Eq.refl [1]) boolE b
/-- `Eq.refl n` for an expression `n` of type `Nat`. -/
def rfN (n : Expr) : Expr := mkApp2 (mkConst `Eq.refl [1]) natE n
/-- `Eq.refl true`, the proof of a test: the kernel computes the other side. -/
def rfl1 := rfB btrue
/-- The proposition `a = b` in a type `t` of the first universe. -/
def eqs (t a b : Expr) : Expr := mkApp3 (mkConst `Eq [1]) t a b
/-- The proposition `a = true`. -/
def isTrue (a : Expr) : Expr := eqs boolE a btrue
/-- The list of the expressions `l`, with elements of the type `ty`. -/
def listE (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst `List.cons [.zero]) ty a r) (mkApp (mkConst `List.nil [.zero]) ty)
/-- The type `a × b`. -/
def prodT (a b : Expr) : Expr := mkApp2 (mkConst `Prod [0, 0]) a b
/-- The pair `(a, b)` in the type `ta × tb`. -/
def pairE (ta tb a b : Expr) : Expr := mkApp4 (mkConst `Prod.mk [0, 0]) ta tb a b
/-- the value of a definition -/
def defv (n : Name) : CoreM Expr := do
  match (← getEnv).find? n with
  | some (.defnInfo i) => return i.value
  | _ => throwError "no definition {n}"
/-- a natural number, the value of a constant or a literal -/
partial def natOf (e : Expr) : CoreM Nat := do
  match e with
  | .lit (.natVal n) => return n
  | .const n _ => natOf (← defv n)
  | .mdata _ e => natOf e
  | _ => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => natOf n
    | _ => throwError "no number: {e}"
/-- The elements of a list literal. -/
partial def listOf (e : Expr) : CoreM (Array Expr) := do
  let mut e := e; let mut o := #[]
  repeat
    match e.getAppFnArgs with
    | (``List.cons, #[_, a, r]) => o := o.push a; e := r
    | (``List.nil, _) => break
    | _ => throwError "no list"
  return o

/-! ### Templates of the rows -/
/-- `Σ 2^(Y r)` for 32 rows -/
def ones (Y : Nat) : Nat := (2 ^ (32 * Y) - 1) / (2 ^ Y - 1)
/-- one digit `6`, or `2`, for each of the 14 variables -/
def six : Nat := 0x0606060606060606060606060606
/-- One digit `2` for each of the 14 variables. -/
def two : Nat := 0x0202020202020202020202020202
/-- A template: `kind` 0 for relations, 1 for moves, 2 for closing rows; `st` lanes of 192 bits for
each row; `segs`: the numbers of the segments for one row. -/
structure Tp where
  kind : Nat
  st : Nat
  /-- coefficient of the last segment `-(d - 4)`, 0 if there is none -/
  cE : Nat := 0
  segs : Array (Array Nat)
  /-- moves: the constant of the map of the labels -/
  gb : Nat := 0
  grp : Array (Nat × Int) := #[]
  /-- relations: `20 host + 5 i + j`; moves: number of the change -/
  ix : Nat := 0
  /-- relations: the sector, and `Σ 256^a` over the other variables -/
  s : Nat := 0
  q1 : Nat := 0
  nums : Array Nat := #[]
  f : Nat := 0
  f0 : Nat := 0
  /-- moves with more than 1000 terms: the number of blocks of segments after the first one -/
  blocks : Option Nat := none
  deriving Inhabited
/-- the numbers of a relation for all sectors, from the constant `RR` -/
def readRel (r : Nat) : CoreM (Nat × Nat × Array (Nat × Nat × Nat × Array Nat)) := do
  let a := (← defv (.str hst s!"RR{r / 20}_{r % 20}")).getAppArgs
  let sg ← (← listOf a[2]!).mapM fun g => do
    let b := g.getAppArgs; let v ← (← listOf b[3]!).mapM fun w => w.getAppArgs.mapM natOf
    return (← natOf b[0]!, ← natOf b[1]!, ← natOf b[2]!, v.flatten)
  return (← natOf a[0]!, ← natOf a[1]!, sg)
/-- the template of a relation in the sector `s`, as `relS` -/
def tpRel (R : Nat × Nat × Array (Nat × Nat × Nat × Array Nat)) (ix s f : Nat) : Tp := Id.run do
  let mut sg := #[]
  for (o, k0, m0, v) in R.2.2 do
    let mut k := k0; let mut m := m0; let mut x := 0; let mut y := 0
    for a in [0:14] do
      if s.testBit a then k := k + v[6*a]!; m := m ||| v[6*a+1]!; x := x + v[6*a+2]!
      else k := k + v[6*a+3]!; m := m ||| v[6*a+4]!; y := y + v[6*a+5]!
    sg := sg.push #[o, k, x, y, m]
  let q1 := (List.range 14).foldl (fun u a => if s.testBit a then u else u + 256 ^ a) 0
  return { kind := 0, st := R.1, cE := R.2.1, segs := sg, ix := ix, s := s, q1 := q1, f := f }
/-- a change: families, `gb`, `grp`, the forms -/
structure Mp where
  f1 : Nat
  f0 : Nat
  gb : Nat
  grp : Array (Nat × Int)
  fs : Array (Array (Nat × Int))
  deriving Inhabited
/-- the sum of two sorted polynomials -/
def merge (a b : Array (Nat × Int)) : Array (Nat × Int) := Id.run do
  let mut o := #[]; let mut i := 0; let mut j := 0
  while i < a.size || j < b.size do
    if j ≥ b.size || (i < a.size && a[i]!.1 < b[j]!.1) then o := o.push a[i]!; i := i + 1
    else if i ≥ a.size || b[j]!.1 < a[i]!.1 then o := o.push b[j]!; j := j + 1
    else o := o.push (a[i]!.1, a[i]!.2 + b[j]!.2); i := i + 1; j := j + 1
  return o
/-- the template of a move with the numerators `is`, as `movS`, or as `longSegments` if there are more
than 1000 terms -/
def tpMov (m : Mp) (ix : Nat) (is : Array Nat) : Tp := Id.run do
  let mut E : Array (Nat × Int) := #[(0, 1)]
  for a in is.reverse do
    let mut r := #[]
    for (k, z) in m.fs[a]! do r := merge r (E.map fun u => (u.1 + k, u.2 * z))
    E := r
  let b0 := two <<< 16; let mut sg := #[]; let mut K := b0 + 1; let mut O := 0; let mut w := 1; let mut t := 1; let mut g := 0; let mut st := 1
  let long := E.size > 1000; let mut i := 0
  for (k, z) in E do
    -- in the long form the numbers of the segments begin again after each 1240 terms
    let new := long && i > 0 && i % 1240 == 0; i := i + 1
    if t == 20 || new then sg := sg.push #[O, K, w]; g := if new then 1 else g + 1; K := 0; O := 0; w := 0; t := 0
    let ln := b0 + (32 * g + t) <<< 133 + (if z ≥ 0 then z.natAbs + 1 <<< 190 else z.natAbs) - k <<< 16
    K := K + ln <<< (192 * t); O := O + 1 <<< (192 * t); t := t + 1; st := max st t
  sg := sg.push #[O, K, w]
  return { kind := 1, st := max 2 st, segs := sg, gb := m.gb, grp := m.grp, ix := ix, nums := is, f := m.f1, f0 := m.f0, blocks := if long then some ((E.size - 1) / 1240) else none }
/-- the template of closing rows -/
def tpClose : Tp := { kind := 2, st := 2, segs := #[#[1, 1, 0, 0, 0]] }

/-! ### Records of 32 rows -/
/-- 32 rows with the template number `tp`: the powers `u`, the numerators `M` with denominator `D`,
`b` bits and lowest order `k0`, `g` of them side by side; `v`: the multipliers for the denominator of
the table, modulo `2^(W E)`, for the sums at the labels (empty for a new closing row); `src`: the
closing row of a file which is repeated here -/
structure Rec where
  tp : Nat
  n : Nat
  u : Nat
  k0 : Nat
  D : Nat
  g : Nat
  b : Nat
  M : Nat
  v : Array Nat
  src : Option (Name × Nat) := none
  deriving Inhabited
/-- the possible numbers of rows side by side -/
def sides : Array Nat := #[32, 16, 11, 8, 7, 6, 5, 4, 3, 2, 1]
/-- `Σ_{k < E - k0} c 2^(W k)` -/
def lanes (c k0 : Nat) : Nat := c * units[k0]!
/-- The bits of a numerator if `g` rows stand side by side and `sc` is the factor to the common
denominator: `sc` times the numerator has to be at most `2^(W-18)`, a condition of the library. -/
def numeratorBits (g sc : Nat) : Nat := min (W / g) (W - 18 - Nat.log2 sc)
/-- For all rows together, in each coefficient the bits that differ from the next lower bit, in the
form where the sign is the highest bit. The highest of them says how many bits are needed. -/
def usedBits (k0 : Nat) (x : Array Int) : Nat :=
  let h := lanes (2 ^ (W - 1)) k0; x.foldl (fun u (y : Int) => let t := (y + (h : Int)).toNat ^^^ h; u ||| (t ^^^ t <<< 1)) 0
/-- Do all coefficients of the rows with the number `u = usedBits k0 x` have at most `b` bits, with
the sign? -/
def fits (k0 b u : Nat) : Bool := (u &&& lanes (2 ^ W - 2 ^ b) k0) == 0
/-- the rows as signed numbers `Σ y_k 2^(W k)` -/
def rowsOf (n k0 g b M : Nat) : Array Int :=
  let B := W / g; let m := lanes (2 ^ b - 1) k0; let c := lanes (2 ^ (b - 1)) k0
  (Array.range n).map fun r => (((M >>> (B * (r % g) + W * (E - k0) * (r / g))) &&& m : Nat) : Int) - (c : Int)
/-- The rows from the text: in `x` for each order `k` the numbers of all rows with `w[k]` bits, each
with `2^(w[k]-1)` added; the row `r` is multiplied by `f[r]`. -/
def rowsText (n : Nat) (w f : Array Nat) (x : Nat) : Array Int := Id.run do
  let mut a := Array.replicate n 0; let mut b := 0; let mut p := 0
  for k in [0:w.size] do
    let l := w[k]!
    if l > 0 then
      let m := 2 ^ l - 1; let s := W * k; b := b + 2 ^ (l - 1 + s); let y := (x >>> p) &&& (2 ^ (l * n) - 1); p := p + l * n
      for r in [0:n] do a := a.modify r (· ||| ((y >>> (l * r)) &&& m) <<< s)
  let c : Int := (b : Nat); return a.mapIdx fun r (y : Nat) => ((y : Int) - c) * (f[r]! : Int)
/-- the packed number `M` of a record from its rows, `g` rows side by side, `b` bits for a
numerator; the inverse of `rowsOf`; 0 if a numerator needs more bits. Here `u = usedBits k0 x`. -/
def packRows (k0 g b u : Nat) (x : Array Int) : Nat :=
  if !fits k0 b u then 0 else let B := W / g; let b : Int := (lanes (2 ^ (b - 1)) k0 : Nat)
  (List.range ((x.size + g - 1) / g)).foldl (fun M i => M ||| ((List.range g).foldl (fun s j => if h : i * g + j < x.size then s + (x[i * g + j] + b).toNat <<< (B * j) else s) 0) <<< (W * (E - k0) * i)) 0
/-- the powers with 4 bits in the text, with 8 bits and the number `f` of the family in the record
-/
def powers (n f x : Nat) : Nat := Id.run do
  let mut z := (List.range n).foldl (fun z r => z ||| ((x >>> (56 * r)) &&& (2 ^ 56 - 1)) <<< (128 * r)) 0
  let rep := fun (w k : Nat) => (2 ^ (w * k) - 1) / (2 ^ w - 1)
  for s in [32, 16, 8, 4] do let m := (2 ^ s - 1) * rep (4 * s) (128 * n / (4 * s)); let m := m ||| m <<< (2 * s); let m := if s == 32 then (2 ^ 32 - 1) * rep 128 n else m; z := (z &&& m) ||| ((z >>> s) &&& m) <<< (2 * s)
  return z ||| f * (rep 128 n) <<< 112
/-- the multipliers from the rows, `sc` is the denominator of the table divided by that of the
record -/
def scaled (x : Array Int) (k0 sc : Nat) : Array Nat :=
  let m : Int := (2 ^ (W * (E - k0)) : Nat); x.map fun (y : Int) => let z := y * (sc : Int); (if z < 0 then z + m else z).toNat <<< (W * k0)
/-- the powers with 128 bits for each row in lanes of `Y` bits -/
def spread (Y n u : Nat) : Nat := (List.range n).foldl (fun U r => U ||| ((u >>> (128 * r)) % 2 ^ 128) <<< (Y * r + 16)) 0
/-- a checked segment as numbers -/
structure Sc where
  c : Nat
  g : Nat
  isE : Bool
  w : Nat
  q : Array Nat
  deriving Inhabited
/-- The 32 digits of `f` with `Y` bits each, the lowest first. -/
def digs (Y f : Nat) : Array Nat := let m := 2 ^ Y - 1; (Array.range 32).map fun r => (f >>> (Y * r)) &&& m
/-- the segments of a record: the numbers which the kernel computes -/
def segsOf (t : Tp) (c : Nat) (k : Rec) : Array Sc := Id.run do
  let Y := 192 * t.st; let o := ones Y; let z := 2 ^ (Y * k.n); let mut a := #[]; let mut g := 0; let U0 := spread Y k.n k.u
  let J := (List.range k.n).foldl (fun u r => u + (32 * c + r) <<< (146 + Y * r)) 0
  let cf := 65535 * ((2 ^ (Y * 32) - 1) / (2 ^ 192 - 1)); let wt := fun f => (f &&& cf) % (2 ^ 192 - 1)
  if t.kind == 1 then
    let U := U0 ||| J; let mut I := o * t.gb
    for (m, s) in t.grp do let y := U &&& (o * m); I := I + (if s ≥ 0 then y <<< s.toNat else y >>> (-s).toNat)
    for s in t.segs do let f := I * s[0]! + (o * s[1]!) % z + U * s[2]!; a := a.push ⟨c, g, false, wt f, digs Y f⟩; g := g + 1
  else
    let D := if t.kind == 0 then U0 &&& (o * (t.q1 * 255) <<< 16) else 0
    let U := (U0 - D) ||| J; let K := U + (if t.kind == 2 then 0 else (o * six <<< 16) % z) - D
    for s in t.segs do
      let m := o * s[4]!; let f := K * s[0]! + (o * s[1]!) % z + ((U * s[2]!) &&& m) + ((D * s[3]!) &&& m)
      a := a.push ⟨c, g, false, wt f, digs Y f⟩; g := g + 1
    if t.cE != 0 then
      let f := K <<< 192 + (o * ((two <<< 16 + (16 * 63 * 4 + 2) <<< 133 + t.cE) <<< 192)) % z
      a := a.push ⟨c, g, true, wt f, digs Y f⟩
  return a

/-! ### Places: which row contributes to which label -/
/-- One number for the segment `g` of the record `c`. A record has less than 1024 segments. -/
def segCode (c g : Nat) : Nat := 1024 * c + g
structure Lab where
  hi : UInt64
  lo : UInt64
  deriving BEq, Inhabited
instance : Hashable Lab := ⟨fun l => mixHash l.hi l.lo⟩
/-- The label as one number. -/
def Lab.val (l : Lab) : Nat := l.hi.toNat <<< 64 ||| l.lo.toNat
/-- all places: number of the label (in the order of appearance), code of the segment, the row and
the lane, coefficient with the sign in bit 16 -/
structure Places where
  ix : Std.HashMap Lab Nat := {}
  keys : Array Lab := #[]
  lid : Array Nat := #[]
  code : Array Nat := #[]
  co : Array Nat := #[]
  deriving Inhabited
/-- Adds the places of the segments `S` of one record. -/
def Places.add (P : Places) (S : Array Sc) : Places := Id.run do
  let mut ⟨ix, keys, lid, code, co⟩ := P
  for r in [0:32] do
    for s in S do
      let mut q := s.q[r]!; let mut t := 0
      while q != 0 do
        let c := q % 65536
        if c != 0 then
          let L : Lab := ⟨((q >>> 80) % 2 ^ 53).toUInt64, (q >>> 16).toUInt64⟩
          let i ← match ix[L]? with
            | some i => pure i
            | none => do let i := keys.size; ix := ix.insert L i; keys := keys.push L; pure i
          lid := lid.push i; code := code.push (((segCode s.c s.g <<< 11) ||| (r <<< 6)) ||| t); co := co.push (c ||| ((q >>> 190) % 2) <<< 16)
        q := q >>> 192; t := t + 1
  return ⟨ix, keys, lid, code, co⟩

/-! ### What is left at the labels -/
/-- the sums of all rows at the labels -/
def sums (T : Array Tp) (C : Array Rec) (P : Places) : Array Int := Id.run do
  let mut sum : Array Int := Array.replicate P.keys.size 0
  for i in [0:P.lid.size] do
    let p := P.code[i]!; let k := C[p >>> 21]!; let c := P.co[i]!; let v : Int := (k.v[(p >>> 6) % 32]! : Nat); let t := T[k.tp]!
    let v := if t.cE != 0 && (p >>> 11) % 1024 == t.segs.size then -(v <<< W) else v
    let y := if c ≥ 65536 then ((65536 : Int) - c) * v else (c : Int) * v
    sum := sum.modify P.lid[i]! (· + y)
  return sum
/-- what is left at a label: lowest order, denominator, number of the label, numerators -/
structure Left where
  k0 : Nat
  D : Nat
  l : Nat
  x : Int
  deriving Inhabited
/-- `x = Σ y_k 2^(W k)`, denominator `D`: lowest order, and the common divisor of `D` and all
numerators `y_k` taken out -/
def reduce (D l : Nat) (x : Int) : Left := Id.run do
  let a := x.natAbs; let k0 := Nat.log2 (a ^^^ (a - 1)) / W; let x := x >>> (W * k0)
  let h : Int := (2 ^ (W - 1) : Nat); let m := 2 ^ W - 1; let y := (x + (lanes (2 ^ (W - 1)) k0 : Int)).toNat
  let mut g := D
  for k in [0:E - k0] do
    let r := ((((y >>> (W * k)) &&& m : Nat) : Int) - h).natAbs % g; if r != 0 then g := Nat.gcd g r
    if g == 1 then return ⟨k0, D, l, x⟩
  return ⟨k0, D / g, l, x / (g : Int)⟩
/-- the first number from `a` to `b` with the property `f`, if this is true from some number on, and
true at `b` -/
partial def first (f : Nat → Bool) (a b : Nat) : Nat := if a ≥ b then b else let m := (a + b) / 2; if f m then first f a m else first f (m + 1) b
/-- The record with the numerators `x` over `dn`, for the denominator `D` of the table: as many rows
side by side as possible. -/
def packedRec (D tp n u k0 dn : Nat) (x : Array Int) (v : Array Nat) : Rec :=
  let sc := D / dn; let y := usedBits k0 x; let g := sides[first (fun i => fits k0 (numeratorBits sides[i]! sc) y) 0 10]!
  let b := numeratorBits g sc; { tp := tp, n := n, u := u, k0 := k0, D := dn, g := g, b := b, M := packRows k0 g b y x, v := v }
/-- A record of closing rows. Its numerators get as few bits as possible, so that the record also has
room in a table with a larger common denominator. -/
def closeRec (tp : Nat) (D : Nat) (lab : Nat → Nat) (a : Array Left) : Rec :=
  let k0 := a.foldl (fun m r => min m r.k0) E; let dn := a.foldl (fun m r => Nat.lcm m r.D) 1
  let x : Array Int := a.map fun r => r.x * (((dn / r.D) <<< (W * (r.k0 - k0)) : Nat) : Int)
  let k := packedRec D tp a.size ((List.range a.size).foldl (fun u r => u ||| lab a[r]!.l <<< (128 * r)) 0) k0 dn x #[]
  let y := usedBits k0 x; let b := first (fun b => fits k0 b y) 1 k.b; { k with b := b, M := packRows k0 k.g b y x }

/-! ### The table -/
def LV : Nat := 13
/-- The constant `RT` of the table, the root of the tree of records, as an expression. -/
def RT := cn (tn "RT")
/-- The name of the node `p` at depth `k` of the tree of records; the root is `RT`. -/
def rn (k p : Nat) : Name := if k == 0 then tn "RT" else tP "R" k p
/-- The constant of the library for the number of lanes of the template. -/
def stC (t : Tp) : Expr := lb s!"stC{t.st}"
/-- the names of the labels, the numerators and the test of a closing record; those of a repeated
record belong to its file -/
def closeN (c : Nat) (k : Rec) : Expr × Expr × Expr :=
  let (nm, i) := k.src.getD (tab, c); (cn (.num (.str nm "U") i), cn (.num (.str nm "NU") i), cn (.num (.str nm "CU") i))
/-- the multipliers of the record `k` with the number `c`; `closes`: is it a closing record? -/
def mulE (closes : Bool) (c : Nat) (k : Rec) : Expr :=
  mkAppN (lb "multipliers") #[cn (tn "DN"), nl k.n, nl k.g, nl k.b, nl k.k0, nl k.D, if closes then (closeN c k).2.1 else nl k.M]
/-- The segments of a template as numbers, in the form of `relS` and `movS`. -/
def segments (t : Tp) : Expr :=
  let o := mkApp (lS "StC" "o") (stC t); let all := fun (n : Nat) => mkApp2 (cn `Nat.mul) o (nl n)
  let l := t.segs.map fun g => if t.kind == 1 then mkAppN (lS "Sg" "M") #[nl g[0]!, all g[1]!, nl g[2]!]
    else mkAppN (lS "Sg" "I") #[nl g[0]!, all g[1]!, nl g[2]!, nl g[3]!, all g[4]!]
  listE (lb "Sg") (if t.cE == 0 then l else l.push (mkApp (lS "Sg" "E") (all ((two <<< 16 + (16 * 63 * 4 + 2) <<< 133 + t.cE) <<< 192)))).toList
/-- Adds for each template of relations or moves the list `SG` of its segments, and the theorem `SQ`
that they are those of the definition. For a move with more than 1000 terms the theorem `SQ` begins
with the test of the template; in one theorem the kernel computes the expansion only once. -/
def addSegments (T : Array Tp) : CoreM Unit := do
  let ty := mkApp (mkConst `List [0]) (lb "Sg")
  for i in [0:T.size] do
    let t := T[i]!; let o := mkApp (lS "StC" "o") (stC t); let sg := cn (tI "SG" i)
    if t.kind < 2 then
      df (tI "SG" i) ty (segments t)
      let M := cn (tI "M" t.ix); let fs := mkApp (lS "Mv" "fs") M; let is := listE natE (t.nums.toList.map nl)
      let rf := mkApp2 (mkConst `Eq.refl [1]) ty sg
      match t.blocks with
        | none => thm (tI "SQ" i) (eqs ty (if t.kind == 0 then mkApp3 (lb "relS") o (ho s!"RR{t.ix / 20}_{t.ix % 20}") (nl t.s) else mkApp4 (lb "movS") o fs is (nl 1)) sg) rf
        | some b =>
          let x := isTrue (mkApp3 (lb "longTemplateTest") M (nl b) is); let y := eqs ty (mkApp3 (lb "longSegments") o (nl b) (mkApp2 (lb "expT") fs is)) sg
          thm (tI "SQ" i) (mkApp2 (cn `And) x y) (mkApp4 (cn `And.intro) x y rfl1 rf)
/-- the records, the tree, and the theorems `T.c`; the result has the nodes of the tree by their depth
and their place -/
def addTable (T : Array Tp) (C : Array Rec) : CoreM (Array (Array Expr)) := do
  let nd := C.size; let nil := lS "Tr" "nil"; let tr := lb "Tr"; let mut F := #[]
  for c in [0:nd] do
    let k := C[c]!; let t := T[k.tp]!; let v := mulE (t.kind == 2) c k; let u := (closeN c k).1
    if t.kind == 2 && k.src.isNone then df (tI "U" c) natE (nl k.u) true; df (tI "NU" c) natE (nl k.M) true
    if t.kind == 2 then df (tI "V" c) (lb "VR") v true
    let d := match t.kind with
      | 0 => mkAppN (lb "relationRecord") #[stC t, cn (tI "SG" k.tp), nl t.q1, nl c, nl k.n, nl k.u, v]
      | 1 => mkAppN (lb "moveRecord") #[stC t, cn (tI "M" t.ix), cn (tI "SG" k.tp), nl c, nl k.n, nl k.u, v]
      | _ => mkAppN (lb "closeD") #[stC t, nl c, nl k.n, u, cn (tI "V" c)]
    df (tI "D" c) (lb "Dat") d (ex := t.kind == 2); F := F.push d.appFn!
  let mut R : Array (Array Expr) := Array.replicate (LV + 1) #[]
  for i in [0:LV + 1] do
    let k := LV - i; let mut a := #[]
    for p in [0:(nd + 2 ^ i - 1) / 2 ^ i] do
      let ch := fun (q : Nat) => (R[k + 1]!)[q]?.getD nil
      a := a.push (← nodeD k (rn k p) tr (if i == 0 then mkApp (lS "Tr" "lf") (cn (tI "D" p)) else mkApp2 (lS "Tr" "nd") (ch (2 * p)) (ch (2 * p + 1))))
    R := R.set! k a
  let node := fun (k p : Nat) (t : Expr) => mkApp4 (lb "Node") RT (nl k) (nl p) t
  let mut N : Array Expr := #[← nodeT 0 (tP "TN" 0 0) (node 0 0 RT) (mkApp (lb "node0") RT)]
  for k in [0:LV] do
    let i := LV - k; let mut a := #[]; let ch := fun (q : Nat) => (R[k + 1]!)[q]?.getD nil
    for p in [0:(nd + 2 ^ i - 1) / 2 ^ i] do
      for b in [0:2] do
        if b == 0 || (2 * p + b) * 2 ^ (i - 1) < nd then
          a := a.push (← nodeT (k + 1) (tP "TN" (k + 1) (2 * p + b)) (node (k + 1) (2 * p + b) (ch (2 * p + b)))
            (mkAppN (lb (if b == 0 then "nodeL" else "nodeR")) #[RT, nl k, nl p, ch (2 * p), ch (2 * p + 1), N[p]!]))
    N := a
  for c in [0:nd] do
    let d := cn (tI "D" c); let m := mulE (T[C[c]!.tp]!.kind == 2) c C[c]!; let A := mkApp4 (lb "Node") RT (lb "lev") (nl c) (mkApp (lS "Tr" "lf") d)
    let v := .lam `v (lb "VR") (mkApp2 (mkConst `Eq.refl [1]) (lb "VR") (.bvar 0)) .default
    let h := mkAppN (lb "goodD_multipliers") (#[F[c]!, v] ++ m.getAppArgs ++ #[rfl1, rfl1, rfl1, rfl1, rfl1])
    thm (tI "T" c) (mkApp3 (lb "Tie") RT (nl c) d) (mkApp4 (cn `And.intro) A (mkApp (lb "GoodD") d) N[c]! h)
  return R

/-! ### The functions of the library with the table put in

Constants `T.X.f` instead of `f T.RT`: cheaper for the kernel at every label. -/
/-- is it one of the two namespaces of the library? -/
def inLib (p : Name) : Bool := p == lib || p == base
/-- Is `n` a name of the library, or the constructor of `HC`? -/
def isL (n : Name) : Bool := match n with | .str p _ => inLib p || n == .str (lN "HC") "mk" | _ => false
/-- The name of the copy, with the table put in, of the constant `s` of the library. -/
def xN (s : String) : Name := .str (tn "X") s
/-- The name of the copy of `n` if `n` is a constant of the library, and otherwise `n`. -/
def toX (n : Name) : Name := if n == .str (lN "HC") "mk" then .str (xN "HC") "mk" else match n with | .str p s => if inLib p then xN s else n | n => n
/-- the number of the field of a projection function -/
def fieldNo (st fd : String) : Option Nat := match st, fd with
  | "Row", "q" => some 0 | "Row", "v" => some 1 | "Run", "run" => some 0 | "VP", "s" => some 0 | "VP", "b" => some 1 | "VP", "o" => some 2
  | "VL", "s" => some 0 | "VL", "b" => some 1 | "VL", "a" => some 2 | "VL", "o" => some 3 | "VL", "k" => some 4 | _, _ => none
partial def trX (S : NameSet) (e : Expr) : Expr := e.replace fun e => match e with
  | .app (.const n _) a => if a.isConstOf (tn "RT") && S.contains n then some (cn (toX n)) else none
  | .app (.app (.const (.str (.str p st) fd) _) _) h => if inLib p then (fieldNo st fd).map fun i => .proj (lN st) i (trX S h) else none
  | .proj n i b => if n == lN "HC" then some (.proj (xN "HC") i (trX S b)) else none
  | _ => none
partial def instX (S : NameSet) (done : IO.Ref NameSet) (n : Name) : CoreM Unit := do
  if (← done.get).contains n then return
  let hc := lN "HC"; done.modify (·.insert n)
  if n == .str hc "mk" then instX S done hc; return
  let some c := (← getEnv).find? n | throwError "no {n}"
  -- equal parts are one object: the kernel then finds their values without a comparison
  let sub := fun (e : Expr) => ShareCommon.shareCommon' (trX S (e.bindingBody!.instantiate1 RT))
  let dep := fun (e : Expr) => do for m in e.getUsedConstants do if S.contains m then instX S done m
  dep c.type
  match c with
  | .defnInfo v => dep v.value; df (toX n) (sub v.type) (sub v.value)
  | .thmInfo v => dep v.value; thm (toX n) (sub v.type) (sub v.value)
  | .inductInfo _ =>
    let some k := (← getEnv).find? (.str hc "mk") | throwError "no constructor"
    dep k.type; add <| .inductDecl [] 0 [{ name := xN "HC", type := sub c.type, ctors := [{ name := .str (xN "HC") "mk", type := sub k.type }] }] false
  | _ => throwError "{n} is neither a definition nor a theorem"
/-- all functions of the modules of `HC` and of `hcR` -/
def instAll : CoreM Unit := do
  let env ← getEnv; let hc := lN "HC"
  let mods := fun (n : Name) => match env.getModuleIdxFor? n with | some i => env.header.moduleData[i]!.constNames | none => #[]
  -- the functions for the places of a label are in several modules, `TableFunctions`,
  -- `TableFunctionsOne`, …
  let some i0 := env.getModuleIdxFor? hc | throwError "no module of {hc}"
  let m0 := toString env.header.moduleNames[i0]!; let mut S : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    if (toString env.header.moduleNames[i]!).startsWith m0 then for n in env.header.moduleData[i]!.constNames do if isL n then S := S.insert n
  S := (mods (lN "hcR")).foldl (fun S n => match n with
    | .str p x => if inLib p && (x.startsWith "hc" || x == "okRC" || x == "okSC") then S.insert n else S
    | _ => S) S
  let done ← IO.mkRef ({} : NameSet)
  for n in S.toList do
    if n == hc || n == .str hc "mk" || (match env.find? n with | some (.defnInfo _) => true | some (.thmInfo _) => true | _ => false) then instX S done n

/-! ### Labels -/
def xE (s : String) : Expr := cn (xN s)
/-- Adds the theorems `TE`, one for each segment of a template: is its coefficient `-(d - 4)`? They
hold for all records with this template. -/
def addKinds (T : Array Tp) : CoreM Unit := do
  for i in [0:T.size] do
    let t := T[i]!; let last := t.cE != 0
    let l := if t.kind < 2 then cn (tI "SG" i) else listE (lb "Sg") [mkAppN (lS "Sg" "I") #[nl 1, mkApp (lS "StC" "o") (stC t), nl 0, nl 0, nl 0]]
    for g in [0:t.segs.size + (if last then 1 else 0)] do
      let e := if g == t.segs.size then btrue else cn `Bool.false
      thm (tP "TE" i g) (eqs boolE (mkApp2 (lb "isE") l (nl g)) e) (rfB e)
/-- Adds the definition `H` for the segment `s` of a record with the template number `tp`. -/
def addSeg (T : Array Tp) (tp : Nat) (s : Sc) : CoreM Unit := do
  let y := nl (192 * T[tp]!.st)
  df (tI "H" (segCode s.c s.g)) (xE "HC") (mkAppN (xE (if s.isE then "hcS" else "hcR"))
    #[nl s.c, nl s.g, y, cn (tI "D" s.c), cn (tI "T" s.c), cn (tP "TE" tp s.g), rfN y])
/-- the functions for `n` negative and `m - n` positive places, and for blocks of places -/
structure Fns where
  g : Array Expr
  p : Array Expr
  n : Array Expr
  gv : Expr
  pn : Expr
  e0 : Expr
/-- The functions of the library which read the places of a label. -/
def fns : Fns := ⟨(Array.range 169).map fun i => xE s!"g{i / 13}_{i % 13}", (Array.range 17).map fun i => xE s!"fP{i}", (Array.range 17).map fun i => xE s!"fN{i}", xE "gv", xE "pn", xE "e0"⟩
/-- one label: difference `d` to the last one, `m` places, first the `n` negative ones, and the
following labels `r` -/
def label (F : Fns) (d : Expr) (n m : Nat) (pl : Array Expr) (r : Expr) : Expr := Id.run do
  if m ≤ 12 then return mkApp (mkAppN (mkApp F.g[13 * n + (m - n)]! d) pl) r
  let blk := fun (a b : Nat) (fs : Array Expr) (x : Expr) => Id.run do
    let mut x := x; let mut b := b
    while b > a do let s := min 16 (b - a); x := mkApp (mkAppN fs[s]! (pl.extract (2 * (b - s)) (2 * b))) x; b := b - s
    return x
  return mkApp3 F.gv d (blk 0 n F.n (mkApp F.pn (blk n m F.p F.e0))) r
/-- Where the groups of labels end: 256 labels in a group, or less if the sum of the coefficients
`w` would exceed `131071`, the limit of the test `chS`. -/
def groups (w : Array Nat) : Array Nat := Id.run do
  let mut o := #[]; let mut a := 0; let mut s := 0
  for j in [0:w.size] do
    if j == a + 256 || (j > a && s + w[j]! > 131071) then o := o.push j; a := j; s := 0
    s := s + w[j]!
  return if w.size > 0 then o.push w.size else o
/-- All labels in ascending order, in groups; result: last label, sum of the weights, the proof.
There are at least four theorems, each for a range of groups, and more if there are more than 380000
places: the kernel keeps what it has computed until a theorem ends, so one theorem for all groups
needs twice the memory in the same time. The last theorem also says that the sum of the weights is
the weight of the table. A theorem takes at most 1800 allocations for each row, and the kernel allows
`2 * 10 ^ 8`, enough for 95000 places. -/
def addLabels (P : Places) : CoreM (Nat × Nat × Expr) := do
  let nL := P.keys.size
  let mut at_ : Array (Array Nat) := Array.replicate nL #[]
  for i in [0:P.lid.size] do at_ := at_.modify P.lid[i]! (·.push i)
  let ord := (Array.range nL).qsort fun a b => let x := P.keys[a]!; let y := P.keys[b]!; x.hi < y.hi || (x.hi == y.hi && x.lo < y.lo)
  let F := fns; let hc := xN "HC"; let Hn := tn "H"; let lits := (Array.range 64).map nl; let val := fun (j : Nat) => P.keys[ord[j]!]!.val
  let ends := groups (ord.map fun l => at_[l]!.foldl (fun s i => s + P.co[i]! % 65536) 0)
  let step := ends.size / max 4 (P.lid.size / 95000 + 1) + 1
  let mut last := 2 ^ 175; let mut sm := 0; let mut pr := mkApp (lb "ch0") RT; let mut b := 0
  for a in [0:ends.size] do
    let e := ends[a]!; let mut we := 0; let mut r := xE "fin"
    for jj in [0:e - b] do
      let j := e - 1 - jj; let mut N := #[]; let mut Q := #[]
      for i in at_[ord[j]!]!.reverse do
        let p := P.code[i]!; let c := P.co[i]!; let h := Expr.proj hc ((p >>> 6) % 32) (cn (.num Hn (p >>> 11))); let t := lits[p % 64]!
        if c ≥ 65536 then N := (N.push h).push t; we := we + c - 65536 else Q := (Q.push h).push t; we := we + c
      let d := if j == 0 then val 0 - 1 else val j - val (j - 1) - 1
      r := label F (nl d) (N.size / 2) ((N.size + Q.size) / 2) (N ++ Q) r
    let nx := val (e - 1) + 2 ^ 175; let R := nx * 2 ^ 32 + we
    pr := mkAppN (lb "chS") #[RT, nl last, nl sm, nl nx, nl (sm + we), nl R, nl we, r, rfN (nl R), pr, rfl1, rfl1, rfl1, rfl1, rfl1]
    if we > 131071 then throwError "the sum of the coefficients at the label {val b} is {we}, more than 131071: its rows have to stand in two files"
    last := nx; sm := sm + we; b := e
    if a % step == step - 1 || e == nL then
      let ch := mkApp3 (lb "Ch") RT (nl last) (nl sm)
      if e == nL then
        let w := isTrue (mkApp2 (cn `Nat.beq) (mkApp2 (lb "treeWeight") RT (nl LV)) (nl sm))
        thm (tn "CHN") (mkApp2 (cn `And) ch w) (mkApp4 (cn `And.intro) ch w pr rfl1)
      else thm (tI "CH" a) ch pr; pr := cn (tI "CH" a)
  return (last, sm, cn (tn "CHN"))
/-- The theorem `GD.0.0`: all records of the table are good. -/
def addGood (R : Array (Array Expr)) (nd : Nat) : CoreM Unit := do
  let mut a := (Array.range nd).map fun c => mkApp4 (lb "ag_lf") RT (nl c) (cn (tI "D" c)) (cn (tI "T" c))
  for j in [0:LV] do
    let k := LV - 1 - j; let mut b := #[]
    for p in [0:(a.size + 1) / 2] do
      let l := R[k + 1]![2 * p]!; let (r, h) := match a[2 * p + 1]? with
        | some h => (R[k + 1]![2 * p + 1]!, h)
        | none => (lS "Tr" "nil", mkApp (lb "ag_nil") (nl j))
      b := b.push (← nodeT k (tP "GD" k p) (mkApp2 (lb "AG") (nl (j + 1)) R[k]![p]!) (mkAppN (lb "ag_nd") #[nl j, l, r, a[2 * p]!, h]))
    a := b

/-! ### The meaning of the rows -/
/-- the tests of the records, the tree of their kinds, the file; closing rows are the records from
`a` on, those of vanishing sectors the records from `z` on -/
def meaning (R : Array (Array Expr)) (T : Array Tp) (C : Array Rec) (a z : Nat) : CoreM Unit := do
  let mut KO : Array Expr := #[]
  let nd := C.size; let fam := ho "famS"; let kt := lb "KT"; let nf := (← listOf (← defv (.str hst "famS"))).size
  let ktC := fun s => lS "KT" s; let ak := fun s => lS "AllK" s
  let blt := fun (x y : Nat) => mkApp3 (cn `Nat.le_of_ble_eq_true) (nl x) (nl y) rfl1
  for c in [0:nd] do
    let k := C[c]!; let t := T[k.tp]!; let S := stC t; let SO := ho s!"SO{t.st}";
    match t.kind with
    | 0 =>
      let nm := s!"{t.ix / 20}_{t.ix % 20}"; let sn := tI "SE" t.s
      unless (← getEnv).contains sn do
        thm sn (mkApp2 (lb "SecOk") (nl t.s) (nl t.q1)) (mkApp4 (cn `And.intro) (mkApp4 (mkConst `LT.lt [0]) natE (cn `instLTNat) (nl t.s) (nl 2048))
          (eqs natE (nl t.q1) (mkApp (lb "notS") (nl t.s))) (blt (t.s + 1) 2048) (rfN (nl t.q1)))
      KO := KO.push (mkAppN (lb "relationRecord_rowsOk") #[fam, S, ho ("RR" ++ nm), nl (t.ix / 20), nl (t.ix % 20 / 5), nl (t.ix % 5), nl t.f, nl t.s, nl t.q1, nl c,
        nl k.n, nl k.u, mulE false c k, cn (tI "SG" k.tp), cn (tI "SQ" k.tp), SO, ho ("RO" ++ nm), ho s!"FM{t.f}", cn sn, rfl1, rfl1, rfl1, rfl1])
    | 1 =>
      let x := #[fam, S, cn (tI "M" t.ix), nl t.f, nl t.f0, nl c, nl k.n, nl k.u]; let is := listE natE (t.nums.toList.map nl); let sg := cn (tI "SG" k.tp); let sq := cn (tI "SQ" k.tp); let mo := cn (tI "MO" t.ix)
      KO := KO.push (match t.blocks with
        | none => mkAppN (lb "moveRecord_rowsOk") (x ++ #[is, mulE false c k, sg, sq, SO, mo, rfl1, rfl1, rfl1])
        | some b => mkAppN (lb "longMoveRecord_ok") (x ++ #[nl b, is, mulE false c k, sg, sq, SO, mo, rfl1, rfl1, rfl1, rfl1]))
    | _ =>
      let (u, _, cu) := closeN c k; let v := cn (tI "V" c)
      if k.src.isNone then thm (tI "CU" c) (isTrue (mkApp3 (lb "closeU") (nl nf) (nl k.n) u)) rfl1
      KO := KO.push (mkAppN (lb "close_chunk") #[fam, S, nl nf, nl c, nl k.n, u, v, SO, rfl1, rfN (nl nf), rfl1, rfl1, cu])
  let nil := lS "Tr" "nil"; let mut m := nd; let mut K : Array Expr := #[]; let mut A : Array Expr := #[]
  for i in [0:LV + 1] do
    let k := LV - i; let mut K' := #[]; let mut A' := #[]
    for p in [0:(nd + 2 ^ i - 1) / 2 ^ i] do
      let kn := tP "K" k p; let ty := fun (x : Expr) => mkAppN (lb "AllK") #[fam, nl i, nl p, R[k]![p]!, x]
      if i == 0 then
        let d := cn (tI "D" p); let ko := KO[p]!
        if T[C[p]!.tp]!.kind == 2 then
          let (u, _, _) := closeN p C[p]!; let x ← nodeD k kn kt (mkApp2 (ktC "close") (nl C[p]!.n) u) true; K' := K'.push x; A' := A'.push (← nodeT k (tP "AK" k p) (ty x) (mkAppN (ak "close") #[fam, nl p, nl C[p]!.n, u, d, ko]))
        else let x ← nodeD k kn kt (ktC "rows") true; K' := K'.push x; A' := A'.push (← nodeT k (tP "AK" k p) (ty x) (mkAppN (ak (if T[C[p]!.tp]!.blocks.isSome then "longRows" else "rows")) #[fam, nl p, d, ko]))
      else
        let q := 2 * p + 1; let has := q < m; let l := K[2 * p]!; let r := if has then K[q]! else ktC "no"
        let x ← nodeD k kn kt (mkApp2 (ktC "nd") l r) true; K' := K'.push x
        A' := A'.push (← nodeT k (tP "AK" k p) (ty x) (mkAppN (ak "nd") #[fam, nl (i - 1), nl p, R[k + 1]![2 * p]!, if has then R[k + 1]![q]! else nil, l, r, A[2 * p]!,
          if has then A[q]! else mkApp3 (ak "no") fam (nl (i - 1)) (nl q)]))
    m := (nd + 2 ^ i - 1) / 2 ^ i; K := K'; A := A'
  let K0 := cn (tP "K" 0 0); let hs := #[cn (tP "AK" 0 0), cn (tn "CERT"), ho "famS_lt"]; let fi := mkAppN (lb "mkF") (#[RT, fam, K0] ++ hs)
  df (tn "CA") natE (nl a) true; df (tn "CE") natE (nl nd) true; df (tn "FI") (lb "File") fi true
  thm (tn "EN") (mkAppN (lb "Ends") #[cn (tn "FI"), fam, RT, K0, nl a, nl nd]) (mkAppN (lb "ends_of") (#[RT, fam, K0, nl a, nl nd] ++ hs ++ #[rfl1]))
  if a != 0 then
    thm (tn "EV") (mkAppN (lb "FileEnds") #[cn (tn "FI"), fam, RT, K0, nl a, nl z])
      (mkAppN (cn (.str (.str lib "Ends") "fileEnds")) #[cn (tn "FI"), fam, RT, K0, nl a, nl nd, nl z, cn (tn "EN"), rfl1])
  else
    -- the statement of `only_close` for this table, with the name `FI` for the file
    let some ci := (← getEnv).find? (lN "only_close") | throwError "only_close"
    let x := #[RT, fam, K0] ++ hs ++ #[rfl1]; let t := x.foldl (fun t y => t.bindingBody!.instantiate1 y) ci.type
    thm (tn "OC") (t.replace fun e => if e == fi then some (cn (tn "FI")) else none) (mkAppN (lb "only_close") x)

/-! ### The commands -/
/-- the words of a line, read one after the other -/
abbrev Rd := StateT (Nat × Array String) CoreM
/-- The next word of the line. -/
def Rd.w : Rd String := do let (i, a) ← get; if i < a.size then set (i + 1, a); return a[i]! else throwError "a line of the text is too short"
/-- The next word of the line as a natural number. -/
def Rd.n : Rd Nat := do return (← Rd.w).toNat!
/-- A list in the line: its length, then its items, each read by `x`. -/
def Rd.list {α : Type} (x : Rd α) : Rd (Array α) := do
  let n ← Rd.n; let mut a := #[]
  for _ in [0:n] do a := a.push (← x)
  return a
/-- `P k k' f1 f0 E x y ls C ec fs l1 gb grp`: the definitions `P.m`, `M.m` and the theorem `MO.m`;
lists begin with their length, a term of a form is `i z`: variable `i - 1` (0: constant),
coefficient `z` -/
def readChange (mk : Nat × Array Nat) (m : Nat) : Rd Mp := do
  let big : Rd Nat := return numW mk (← Rd.w); let two : Rd (Nat × Nat) := do let a ← Rd.n; return (a, ← Rd.n)
  let k ← Rd.n; let k' ← Rd.n; let f1 ← Rd.n; let f0 ← Rd.n; let e ← Rd.n; let x ← Rd.list big; let y ← Rd.list big; let ls ← Rd.list two; let c ← Rd.list (Rd.list Rd.n); let ec ← Rd.list two
  let fs ← Rd.list (Rd.list do let i ← Rd.n; return (i, (← Rd.w).toInt!)); let l1 ← big; let gb ← big; let grp ← Rd.list do let u ← big; let (a, b) ← two; return (u, a, b)
  let L := fun (t : Expr) (a : Array Expr) => listE t a.toList; let nn := prodT natE natE; let pr := fun (u : Nat × Nat) => pairE natE natE (nl u.1) (nl u.2); let ft := lb "Ft"; let ln := fun t => mkApp (mkConst `List [0]) t
  let key := fun i => if i == 0 then 0 else 256 ^ (i - 1) <<< 64
  let tm := fun (u : Nat × Int) => mkApp2 (lS "Ft" (if u.2 > 0 then "p" else "n")) (nl (key u.1)) (nl (u.2.natAbs - 1))
  df (tI "P" m) (lb "PC") (mkAppN (lS "PC" "mk") #[nl k, nl k', L natE (x.map nl), L natE (y.map nl), L nn (ls.map pr), nl e, L (ln natE) (c.map fun r => L natE (r.map nl)), L nn (ec.map pr),
    L (ln ft) (fs.map fun l => L ft (l.map tm)), nl l1, nl gb, L (prodT natE nn) (grp.map fun u => pairE natE nn (nl u.1) (pr u.2))])
  df (tI "M" m) (lb "Mv") (mkApp (lS "PC" "mv") (cn (tI "P" m)))
  thm (tI "MO" m) (mkApp4 (lb "MvOk") (ho "famS") (cn (tI "M" m)) (nl f1) (nl f0)) (mkAppN (lS "PC" "mvOk") #[cn (tI "P" m), ho s!"hdS{k}", ho s!"hdS{k'}", nl k, nl k', nl f1, nl f0, ho "famS",
    ho s!"hdS{k}_eq", ho s!"hdS{k'}_eq", rfl1, rfl1, rfl1, rfl1, rfl1])
  return ⟨f1, f0, gb, grp.map fun (u, a, b) => (u, (a : Int) - (b : Int)), fs.map (·.map fun (i, z) => (if i == 0 then 0 else 256 ^ (i - 1), z))⟩
/-- Closing rows of vanishing sectors in groups with a common sector; each row comes with the list of
its sectors, and the sector with the most rows is always the next one. -/
def bySector (x : Array (Array Nat × Left)) : Array (Array Left) := Id.run do
  let mut c : Std.HashMap (Array Nat) (Array Left) := {}; let mut o := #[]
  for (s, a) in x do c := c.insert s ((c.getD s #[]).push a)
  while !c.isEmpty do
    let mut n : Std.HashMap Nat Nat := {}; let mut b := 0; let mut m := 0; let mut g := #[]
    for (s, a) in c do for k in s do n := n.insert k (n.getD k 0 + a.size)
    for (k, v) in n do if v > m || (v == m && k < b) then b := k; m := v
    for (s, a) in c.toArray do if s.contains b then g := g ++ a; c := c.erase s
    o := o.push g
  return o
/-- the table with the common denominator `D` and the records `C` of relations, moves and repeated
closing rows; `cuts`: the labels where a new table of closing rows begins; `check`: the number and
the sum of the labels with closing rows outside the vanishing sectors, if known; `van`: the vanishing
sectors to which a label belongs -/
def main (D : Nat) (T : Array Tp) (C : Array Rec) (cuts : Array Nat) (check : Option (Nat × Nat)) (rep : Bool) (van : Nat → Array Nat) : CoreM Unit := do
  let nS := C.size; let md := 2 ^ (W * E)
  let mut S := (Array.range nS).map fun c => segsOf T[C[c]!.tp]! c C[c]!
  let mut P : Places := {}
  for s in S do P := P.add s
  let nL := P.keys.size; let sum := sums T C P
  -- one closing row for each label where the sum is not zero, in the order of the tables which they
  -- belong to
  let half : Int := (lanes (2 ^ (W - 1)) 0 : Nat); let keys := P.keys; let lab := fun (l : Nat) => keys[l]!.val
  let mut byJ : Array (Array Left) := Array.replicate (cuts.size + 1) #[]; let mut vs : Array (Array Nat × Left) := #[]
  for l in [0:nL] do
    let a := (-sum[l]!) % (md : Int)
    if a != 0 then
      let r := reduce D l (if a + half < (md : Int) then a else a - (md : Int)); let y := lab l
      let z := van y
      if z.isEmpty then byJ := byJ.modify (first (fun i => y < cuts[i]!) 0 cuts.size) (·.push r) else vs := vs.push (z, r)
  let found := byJ.foldl (fun n x => x.foldl (fun (n, c) r => (n + 1, c + lab r.l)) n) (0, 0)
  if let some c := check then if c != found then
    throwError "wrong text: {found.1} labels outside the vanishing sectors have closing rows, their sum is {found.2}, but the line S says {c}"
  let tc := T.size; let T := T.push tpClose; let mut C := C; let mut ja := #[nS]; let mut Q : Array Rec := #[]
  let size := fun (x : Array Left) => x.qsort fun a b => a.k0 < b.k0 || (a.k0 == b.k0 && (a.D < b.D || (a.D == b.D && a.l < b.l))); let asc := fun (x : Array Left) => x.qsort fun a b => lab a.l < lab b.l
  for x in byJ do
    -- in a table of closing rows ascending labels, those with denominator 1 before the others
    let ys := if rep then let (w1, w2) := x.partition fun a => a.D == 1; #[asc w1, asc w2] else #[size x]
    for y in ys do for i in [0:(y.size + 31) / 32] do Q := Q.push (closeRec tc D lab (y.extract (32 * i) (32 * i + 32)))
    ja := ja.push (nS + Q.size)
  -- the closing rows of vanishing sectors, one sector in each record
  for x in bySector vs do
    let y := size x
    for i in [0:(y.size + 31) / 32] do Q := Q.push (closeRec tc D lab (y.extract (32 * i) (32 * i + 32)))
  for k in Q do let s := segsOf tpClose C.size k; C := C.push k; S := S.push s; P := P.add s
  if C.size > 2 ^ LV then
    throwError "too many records for one table: {C.size}, the limit is {(2 ^ LV : Nat)}; {nS} from the text or the files, {C.size - nS} with new closing rows"
  if C.any fun k => k.M == 0 || (D / k.D) <<< (k.b - 1) > 2 ^ (W - 18) then
    throwError "the numerators over the common denominator of the table need more than {W - 18} bits; the denominator has {Nat.log2 D + 1} bits"
  df (tn "DN") natE (nl D) true
  addSegments T
  let R ← addTable T C
  instAll
  addKinds T
  for a in S do for s in a do addSeg T C[s.c]!.tp s
  let (F, sm, pr) ← addLabels P
  addGood R C.size
  thm (tn "CERT") (mkApp (lb "Right") RT) (mkAppN (lb "right_of_weight") #[RT, nl F, nl sm, pr, cn (tP "GD" 0 0)])
  meaning R T C (if rep then 0 else nS) ja.back!
  if !rep then for x in [0:ja.size] do df (tI "JA" x) natE (nl ja[x]!) true
/-- The vanishing sectors to which a label belongs, those that contain its lines; each sector has
the number `4096 f + s` with the number `f` of the family. -/
def vanishing : CoreM (Nat → Array Nat) := do
  let zs ← (← listOf (← defv (.str hst "famS"))).mapM fun k => do
    let l ← listOf (← defv (.str zer s!"zeros{← natOf k}")); l.mapM fun p => natOf p.appFn!.appArg!
  return fun l =>
    let f := l >>> 112; let m := (List.range 11).foldl (fun m a => if (l >>> (8 * a)) % 256 > 8 then m + 2 ^ a else m) 0
    (zs[f]!.filter fun z => m &&& z == m).map (4096 * f + ·)
/-- The work of the command `next_row_table`: reads the records of rows from the text and adds the table.
-/
def rowTable (txt : String) : CoreM Unit := do
  let mk := masks; let mut T : Array Tp := #[]; let mut C : Array Rec := #[]; let mut cuts := #[]; let mut check := none; let mut Ms : Array Mp := #[]
  let mut R : Std.HashMap Nat (Nat × Nat × Array (Nat × Nat × Nat × Array Nat)) := {}; let mut ix : Std.HashMap (Nat × List Nat) Nat := {}
  let lines := (txt.splitOn "\n").map fun l => (l.splitOn " ").toArray
  let dens := fun (w : Array String) => (w[9]!.splitOn ",").map (numW mk)
  let D := lines.foldl (fun D w => if w[0]! == "R" || w[0]! == "M" then (dens w).foldl Nat.lcm D else D) 1
  for w in lines do
    if w[0]! == "J" then cuts := (w.extract 1 w.size).map (numW mk)
    else if w[0]! == "S" then check := some (w[1]!.toNat!, numW mk w[2]!)
    else if w[0]! == "P" then let (m, _) ← (readChange mk Ms.size).run (1, w); Ms := Ms.push m
    else if w[0]! == "R" || w[0]! == "M" then
      let isR := w[0]! == "R"; let i := w[1]!.toNat!; let s := if w[2]! == "-" then [] else (w[2]!.splitOn ",").map String.toNat!; let f := w[3]!.toNat!; let key := (if isR then i else 1000 + i, s)
      if !ix.contains key then
        ix := ix.insert key T.size
        if isR then
          if !R.contains i then R := R.insert i (← readRel i)
          T := T.push (tpRel R[i]! i s.head! f)
        else T := T.push (tpMov Ms[i]! i s.toArray)
      if T[ix[key]!]!.segs.size ≥ 1024 then throwError "too many terms: the move {i} with the numerators {s} needs {T[ix[key]!]!.segs.size} segments, the limit is 1023"
      let n := w[4]!.toNat!; let k0 := w[5]!.toNat!; let u := powers n f (numW mk w[7]!)
      let ds := (dens w).toArray; let dn := ds.foldl Nat.lcm 1; let y := rowsText n ((w[8]!.splitOn ",").map String.toNat!).toArray (ds.map (dn / ·)) (numW mk w[10]!)
      C := C.push (packedRec D ix[key]! n u k0 dn y (scaled y k0 (D / dn)))
    else if w != #[""] then throwError "the line begins with {w[0]!}"
  main D T C cuts check false (← vanishing)
/-- the records of the table number `x` of closing rows in the file `nm`, without the multipliers for
the denominator of the table -/
def closing (nm : Name) (x : Nat) : CoreM (Array Rec) := do
  let a ← natOf (cn (.num (.str nm "JA") x)); let e ← natOf (cn (.num (.str nm "JA") (x + 1))); let mut o := #[]
  for c in [a:e] do
    let u ← natOf (cn (.num (.str nm "U") c)); let w ← defv (.num (.str nm "V") c)
    -- the arguments of `multipliers` after the common denominator
    let A ← (w.getAppArgs.extract 1 w.getAppArgs.size).mapM natOf
    o := o.push { tp := 0, n := A[0]!, u := u, k0 := A[3]!, D := A[4]!, g := A[1]!, b := A[2]!, M := A[5]!, v := #[], src := some (nm, c) }
  return o
/-- The work of the command `next_closing_table`: the table with the closing rows of the files for the
table number `x`, counted from 0, together with what is left at its labels. -/
def closingTable (x : Nat) (files : Array Name) : CoreM Unit := do
  let mut C := #[]
  for n in files do C := C ++ (← closing n x)
  let D := C.foldl (fun D k => Nat.lcm D k.D) 1
  main D #[tpClose] (C.map fun k => { k with v := scaled (rowsOf k.n k.k0 k.g k.b k.M) k.k0 (D / k.D) }) #[] none true fun _ => #[]
/-- the closing records of the file `f` for the table number `x` are the records of the table `j`
from `b` on -/
def tie (f j : Name) (x b : Nat) : CoreM Nat := do
  let nat := fun (n : Name) (s : String) => natOf (cn (.str n s)); let a ← natOf (cn (.num (.str f "JA") x)); let e ← natOf (cn (.num (.str f "JA") (x + 1)))
  if e == a then return b
  let a0 ← nat f "CA"; let e0 ← nat f "CE"; let a1 ← nat j "CA"; let e1 ← nat j "CE"; let fam := ho "famS"; let sr := Name.str j "SR" ++ f.componentsRev.head!
  let c := fun (n : Name) (s : String) => cn (.str n s); let K := fun (n : Name) => cn (.num (.num (.str n "K") 0) 0); let I := fun (n : Name) (s : String) (i : Nat) => cn (.num (.str n s) i)
  let ty := fun (l h : Nat) => mkAppN (lb "SameR") #[c f "DN", c j "DN", c f "FI", c j "FI", nl a, nl b, nl l, nl h]; let mut l := #[]
  for i in [0:e - a] do
    let y := (← defv (.num (.str f "D") (a + i))).getAppArgs; let z := (← defv (.num (.str j "D") (b + i))).getAppArgs; let m := (← defv (.num (.str f "V") (a + i))).getAppArgs; let kc := mkApp2 (mkConst `Eq.refl [1]) (lb "KT") (mkApp2 (lS "KT" "close") y[2]! y[3]!)
    thm (.num sr i) (ty i (i + 1)) (mkAppN (cn (.str (.str lib "SameR") "one")) #[c f "FI", c j "FI", fam, c f "RT", c j "RT", K f, K j, nl a, nl b, nl a0, nl e0, nl a1, nl e1, nl i, c f "EN", c j "EN",
      y[0]!, z[0]!, nl (a + i), nl (b + i), y[2]!, y[3]!, c f "DN", c j "DN", m[2]!, m[3]!, m[4]!, m[5]!, m[6]!, I f "T" (a + i), I j "T" (b + i), rfl1, rfl1, rfl1, rfl1, kc, kc, rfl1, rfl1])
    l := l.push (i, i + 1, cn (.num sr i))
  while l.size > 1 do
    let mut m := #[]
    for i in [0:(l.size + 1) / 2] do
      if 2 * i + 1 < l.size then
        let (x, y, p) := l[2 * i]!; let (_, z, q) := l[2 * i + 1]!; m := m.push (x, z, mkAppN (lS "SameR" "cat") #[c f "DN", c j "DN", c f "FI", c j "FI", nl a, nl b, nl x, nl y, nl z, p, q])
      else m := m.push l[2 * i]!
    l := m
  thm sr (ty 0 (e - a)) l[0]!.2.2
  return b + (e - a)
/-- The theorem `joined`: all files `fs` with the tables `js` of their closing rows are one
certificate, and only the records of the tables from the numbers `totals` on remain. -/
def join (fs js : Array Name) : CoreM Unit := do
  let c := fun (n : Name) (s : String) => cn (.str n s); let K := fun (n : Name) => cn (.num (.num (.str n "K") 0) 0); let fam := ho "famS"
  let nat := fun (n : Name) (s : String) => natOf (cn (.str n s)); let nJ := js.size; let nn := mkApp (mkConst `List [.zero]) natE
  let lst := fun (l : Array Nat) => listE natE (l.toList.map nl)
  let ent := fun (n : Name) => mkAppN (lS "JoinFile" "mk") #[c n "FI", fam, c n "RT", K n]
  let ends := fun (n : Name) (a b : Nat) => mkAppN (lb "Ends") #[c n "FI", fam, c n "RT", K n, nl a, nl b]
  let fileEnds := fun (n : Name) (a z : Nat) => mkAppN (lb "FileEnds") #[c n "FI", fam, c n "RT", K n, nl a, nl z]
  let and := fun (x y : Expr × Expr) => (mkApp2 (cn `And) x.1 y.1, mkApp4 (cn `And.intro) x.1 y.1 x.2 y.2); let tr := (cn `True, cn `True.intro)
  let mut tb := #[]; let mut tp := #[]
  for j in js do
    let a ← nat j "CA"; let e ← nat j "CE"; tb := tb.push (mkApp3 (lS "JoinTable" "mk") (ent j) (nl a) (nl e))
    let some oc := (← getEnv).find? (.str j "OC") | throwError "no {j}.OC"
    tp := tp.push (and (ends j a e, c j "EN") (oc.type, c j "OC"))
  let mut curr := Array.replicate nJ 0; let mut br := #[]; let mut af := #[]; let mut fp := #[]
  for f in fs do
    let b ← (Array.range (nJ + 1)).mapM fun x => natOf (cn (.num (.str f "JA") x)); let mut l := #[]
    for x in [0:nJ] do
      let a := b[x]!; let e := b[x + 1]!; let j := js[x]!
      if a < e then l := l.push (mkAppN (lb "SameR") #[c f "DN", c j "DN", c f "FI", c j "FI", nl a, nl curr[x]!, nl 0, nl (e - a)], cn (Name.str j "SR" ++ f.componentsRev.head!))
    let p := and (fileEnds f b[0]! b[nJ]!, c f "EV") (l.foldr and tr); let nm := .str (tn "part") f.componentsRev.head!.toString; thm nm p.1 p.2; fp := fp.push (p.1, cn nm)
    curr := (Array.range nJ).map fun x => curr[x]! + (b[x + 1]! - b[x]!); br := br.push (lst b); af := af.push (lst curr)
  df (tn "files") (mkApp (mkConst `List [.zero]) (lb "JoinFile")) (listE (lb "JoinFile") (fs.toList.map ent)) true
  df (tn "tables") (mkApp (mkConst `List [.zero]) (lb "JoinTable")) (listE (lb "JoinTable") tb.toList) true
  df (tn "fileDenominators") nn (listE natE (fs.toList.map (c · "DN"))) true; df (tn "tableDenominators") nn (listE natE (js.toList.map (c · "DN"))) true
  df (tn "breaks") (mkApp (mkConst `List [.zero]) nn) (listE nn br.toList) true; df (tn "after") (mkApp (mkConst `List [.zero]) nn) (listE nn af.toList) true
  df (tn "totals") nn (lst curr) true
  let x := #["files", "fileDenominators", "tables", "tableDenominators", "breaks", "after", "totals"].map fun s => cn (tn s)
  let some ci := (← getEnv).find? (lN "joined_lists") | throwError "joined_lists"
  let put := fun (t : Expr) (y : Expr) => t.bindingBody!.instantiate1 y; let ty := x.foldl put ci.type
  thm (tn "numbers") ty.bindingDomain! rfl1
  let y := x.push (cn (tn "numbers")); let ty := put ty y.back!
  let q := fp.foldr and tr; let q' := tp.foldr and tr
  thm (tn "joined") ty.bindingBody!.bindingBody! (mkAppN (lb "joined_lists") (y ++ #[q.2, q'.2]))

end

/-- The names and sizes for the table `n` in the present namespace. The library is the opened
namespace with the constants `coefficientBits` and `orderCount`, the size of the multipliers; if
several are opened, the innermost one. The hosts are those of the list `famS`. -/
def ctx (n : Name) : CoreM Ctx := do
  let ns := fun (s : Name) => do return (← resolveGlobalConstNoOverload (mkIdent s)).getPrefix
  let env ← getEnv; let l := (← resolveGlobalConst (mkIdent `coefficientBits)).map Name.getPrefix
  let some lib := (l.toArray.qsort fun a b => a.getNumParts > b.getNumParts)[0]? | throwError "no library of relations"
  let w ← natOf (cn (lib ++ `coefficientBits)); let e ← natOf (cn (lib ++ `orderCount))
  return { tab := (← getCurrNamespace) ++ n, lib := lib, base := if l.length > 1 then lib.getPrefix else lib, own := fun s => env.contains (.str lib s), hst := ← ns `famS, zer := ← ns `zeros0, W := w, E := e, units := (Array.range (e + 1)).map fun k => (2 ^ (w * (e - k)) - 1) / (2 ^ w - 1) }
/-- Runs `x` with asynchronous elaboration switched off. -/
def noAsync (x : CoreM Unit) : CommandElabM Unit := liftCoreM (withOptions (Elab.async.set · false) x)
/-- See the head of the file. -/
elab "next_row_table " n:ident s:str : command => noAsync do let i ← ctx n.getId; @rowTable i s.getString
/-- See the head of the file. -/
elab "next_closing_table " n:ident x:num "[" fs:ident,* "]" : command => noAsync do
  let i ← ctx n.getId; @closingTable i (x.getNat - 1) (← fs.getElems.mapM fun f => return (← getCurrNamespace) ++ f.getId)
/-- See the head of the file. -/
elab "next_closing_ties " n:ident x:num "[" fs:ident,* "]" : command => noAsync do
  let i ← ctx n.getId; let mut b := 0
  for f in fs.getElems do b ← @tie i ((← getCurrNamespace) ++ f.getId) i.tab (x.getNat - 1) b
/-- See the head of the file. -/
elab "next_joined_tables " n:ident "[" fs:ident,* "]" "[" js:ident,* "]" : command => noAsync do
  let i ← ctx n.getId; let ns ← getCurrNamespace; @join i (fs.getElems.map fun f => ns ++ f.getId) (js.getElems.map fun f => ns ++ f.getId)
end NextTableText
