/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabelTests
public meta import Std.Data.HashMap
public meta import Lean.Elab.Command

/-! # The reader for stored runs

* `trace_text N r"…" r"…"` reads a run. The first text has small numbers: the sizes of the long
  numbers, the registers, the programs with their hints. The second text has the long numbers,
  separated by spaces. The command adds the long numbers `N.c_i`, the registers `N.r_i`, the
  programs `N.prog_j`, and the theorems `N.part_j`: the kernel accepts the part `j`;
* `collect_run N a b` takes the first `b` parts together; from the part `a` on they are the change
  to labels, with the claims `N.start_j` and the tags `N.tags_j`. It adds the table `N.table` of
  the registers, the parts `N.parts` and `N.labels`, the theorems `N.tested` and
  `N.labels_tested`, and `N.reg_zero`, `N.entry_r`: the entries of the table.

Nothing here is trusted: each definition and each theorem goes through the kernel. If the kernel
refuses a part, the command fails. Line breaks in the texts do not count. A command that succeeds
prints nothing. -/

public meta section

namespace QED.FourLoop.LineTrace.PackedTest.Text
open Lean Meta Elab Command

/-! ### Numbers -/

/-- The `n` words of 64 bits from the place `p` on. -/
partial def words (b : ByteArray) (p n : Nat) : Nat :=
  if n == 1 then (b.extract p (p + 8)).toUInt64LE!.toNat
  else
    let k := n / 2
    (words b (p + 8 * k) (n - k)) <<< (64 * k) ||| words b p k

/-- `m` in each of `n` lanes with `w` bits. -/
partial def rep (m w n : Nat) : Nat :=
  if n == 1 then m
  else
    let k := n / 2
    let a := rep m w k
    let a2 := a ||| a <<< (w * k)
    if n % 2 == 1 then a2 ||| m <<< (w * (n - 1)) else a2

/-- The bytes of a text without its line breaks. -/
def bytes (s : String) : ByteArray :=
  let b := s.toUTF8
  if b.data.contains 10 then ⟨b.data.filter (· != 10)⟩ else b

/-- A text with 6 bits in each character `0`, …, `o` as a number, the lowest first. -/
def number (b : ByteArray) : Nat := Id.run do
  let mut b := b
  while b.size % 8 != 0 do b := b.push 48
  let n := b.size
  if n == 0 then return 0
  let mut x := words b 0 (n / 8) - rep 48 8 n
  let mut u := 6
  let mut l := 8
  let mut c := n
  while c > 1 do
    c := (c + 1) / 2
    let lo := rep ((1 <<< u) - 1) (2 * l) c
    x := (x &&& lo) ||| ((x >>> (l - u)) &&& (lo <<< u))
    u := 2 * u
    l := 2 * l
  return x

/-- `n` lanes with `P` bits as lanes with `w` bits. -/
def spread (x P n w : Nat) : Nat := Id.run do
  let p := if n ≤ 1 then 0 else (n - 1).log2 + 1
  let mut x := x
  for i in [:p] do
    let e := p - 1 - i
    let h := P <<< e
    let y := x &&& rep (((1 <<< h) - 1) <<< h) (w <<< (e + 1)) ((n + (2 <<< e) - 1) / (2 <<< e))
    x := (x - y) ||| (y <<< ((w - P) <<< e))
  return x

/-- Small numbers: 5 bits in a character, the lowest first; 32 is added if another one follows. -/
def numbers (b : ByteArray) : Array Nat := Id.run do
  let mut a := #[]
  let mut x := 0
  let mut e := 0
  for c in b do
    let v := c.toNat - 48
    x := x ||| ((v &&& 31) <<< e)
    e := e + 5
    if v < 32 then
      a := a.push x
      x := 0
      e := 0
  return a

/-! ### Terms -/

/-- The readers: a place in the array of the small numbers. -/
abbrev R := StateT Nat (ReaderT (Array Nat) CoreM)

/-- The next number. -/
def nx : R Nat := do
  let p ← get
  let some x := (← read)[p]? | throwError "the text of the run is too short"
  set (p + 1)
  return x

/-- A number as a literal. -/
def lit (n : Nat) : Expr := mkRawNatLit n

/-- A list with its length in front. -/
def many {α} (f : R α) : R (List α) := do
  let n ← nx
  let mut l := []
  for _ in [:n] do l := (← f) :: l
  return l.reverse

/-- A list of numbers as a term. -/
def nl (l : List Nat) : Expr :=
  l.foldr (fun a t => mkApp2 (mkConst ``NL.cons) (lit a) t) (mkConst ``NL.nil)

/-- A change of the layout. -/
def mv : R Expr := do
  let l ← many do
    let m ← nx
    let u ← nx
    let s ← nx
    return (m, u, s)
  return l.foldr (fun (m, u, s) t =>
    mkApp3 (mkConst (if u == 1 then ``Mv.up else ``Mv.dn)) (lit m) (lit s) t) (mkConst ``Mv.nil)

/-- The regions of a step. -/
partial def tree : R Expr := do
  match ← nx with
  | 2 =>
    let m ← nx
    let a ← tree
    let b ← tree
    return mkApp3 (mkConst ``Reg.node) (lit m) a b
  | 1 =>
    let n ← nx
    return mkApp2 (mkConst ``Reg.zero) (lit n) (nl (← many nx))
  | _ =>
    let c ← nx
    let mu ← nx
    let n ← nx
    return mkApp4 (mkConst ``Reg.keep) (lit c) (lit mu) (lit n) (nl (← many nx))

/-- An instruction. -/
def ins : R Expr := do
  match ← nx with
  | 0 => return mkConst ``Ins.one
  | 1 => return mkApp2 (mkConst ``Ins.vec) (nl (← many nx)) (nl (← many nx))
  | 2 => return mkApp2 (mkConst ``Ins.opn) (lit (← nx)) (nl (← many nx))
  | 3 => return mkApp3 (mkConst ``Ins.cls) (lit (← nx)) (nl (← many nx)) (nl (← many nx))
  | _ => return mkApp4 (mkConst ``Ins.mon) (lit (← nx)) (lit (← nx)) (lit (← nx)) (lit (← nx))

/-- The blocks of a register: heads and numbers of lanes. -/
partial def blocks : R Expr := do
  if (← nx) == 0 then
    let c ← nx
    let n ← nx
    return mkApp2 (mkConst ``BT.leaf) (lit c) (lit n)
  let m ← nx
  let a ← blocks
  let b ← blocks
  return mkApp3 (mkConst ``BT.node) (lit m) a b

/-- The long number `i`. -/
def longNo (nm : Name) (i : Nat) : Expr := mkConst (nm ++ (`c).appendIndexAfter i)
/-- The register `i`. -/
def regNo (nm : Name) (i : Nat) : Expr := mkConst (nm ++ (`r).appendIndexAfter i)

/-- The registers: their claims and blocks. -/
def registers (nm : Name) : R (Array (Nat × Nat × Expr)) := do
  let nc ← nx
  for _ in [:2 * nc] do let _ ← nx
  let n ← nx
  let mut l := #[]
  for i in [:n] do
    let b ← nx
    let D ← nx
    let n ← nx
    let w0 ← nx
    let p ← nx
    let vs ← mv
    let ks ← mv
    let o ← nx
    let x := mkAppN (mkConst ``dense) #[lit w0, lit p, lit n, nl (List.range p).reverse, vs, ks,
      lit o, longNo nm (nc + i)]
    if n == 0 then l := l.push (b, D, mkConst ``Blk.nil)
    else l := l.push (b, D, mkApp3 (mkConst ``BT.blk) (← blocks) x (mkConst ``Blk.nil))
  return l

/-- The hint of a step. -/
def hint (nm : Name) : R Expr := do
  if (← nx) == 0 then return mkConst ``Hint.nil
  let k ← nx
  let c ← if k == 0 then pure (lit 0) else longNo nm <$> nx
  let mut sl := []
  for _ in [:k] do
    let e ← nx
    let sh ← nx
    sl := (e, sh) :: sl
  let l := sl.foldl (fun t (e, s) => mkApp3 (mkConst ``SL.cons) (lit e) (lit s) t)
    (mkConst ``SL.nil)
  return mkApp3 (mkConst ``Hint.mk) c l (← tree)

/-- An operation: a change of the layout or a step. -/
def operation (nm : Name) : R Expr := do
  if (← nx) == 0 then
    let r ← nx
    return mkApp2 (mkConst ``LP.rel) (lit r) (← mv)
  let g ← nx
  let b ← nx
  let D ← nx
  let R ← nx
  let l ← many do
    let p ← nx
    let q ← nx
    let r ← nx
    return (p, q, r, ← ins)
  let s := l.foldr (fun (p, q, r, i) t =>
    mkApp5 (mkConst ``PackedTest.Sum.cons) (lit p) (lit q) i (lit r) t)
    (mkConst ``PackedTest.Sum.nil)
  return mkAppN (mkConst ``LP.st) #[lit g, lit b, lit D, lit R, s, ← hint nm]

/-- A part: the size of its patterns, the program, the first registers and those at the end. -/
def part (nm : Name) (rg : Array (Nat × Nat × Expr)) : R (Expr × Expr × Expr × Expr) := do
  let reg (r : Nat) : R (Array Expr) := do
    let some (b, D, _) := rg[r]? | throwError "there is no register {r}"
    return #[lit b, lit D, regNo nm r]
  let N ← nx
  let start ← many nx
  let ops ← many (operation nm)
  let en ← many do
    let i ← nx
    let r ← nx
    return #[lit i] ++ (← reg r)
  let a :: l := en.reverse | throwError "a part must end with a register"
  let z := l.foldl (fun t a => mkAppN (mkConst ``End.cons) (a.push t))
    (mkAppN (mkConst ``End.last) a)
  let mut env := mkConst ``Env.nil
  for r in start do env := mkAppN (mkConst ``Env.cons) ((← reg r).push env)
  return (lit N, ops.foldr mkApp (mkConst ``LP.nil), env, z)

/-! ### Declarations -/

/-- The definition `n`; other files can unfold it. -/
def define (n : Name) (type value : Expr) : CoreM Unit :=
  addDecl (forceExpose := true) <| .defnDecl
    { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
/-- The theorem `n`. The kernel checks it before the command goes on: one long part at a time. -/
def prove (n : Name) (type value : Expr) : CoreM Unit :=
  withOptions (Elab.async.set · false) do
    addDecl <| .thmDecl { name := n, levelParams := [], type, value }
/-- The statement `a = true`. -/
def isTrue (a : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) a (mkConst ``Bool.true)

/-- See the head of the file. -/
elab "trace_text " nm:ident s:str t:str : command => liftCoreM do
  let nm := (← getCurrNamespace) ++ nm.getId
  let ds := t.getString.splitOn " "
  let a := numbers (bytes s.getString)
  let some nc := a[0]? | throwError "the text of the run is empty"
  let mut i := 0
  for d in ds do
    let x := number (bytes d)
    let x := if i < nc then spread x a[1 + 2 * i]! a[2 + 2 * i]! 296 else x
    define (nm ++ (`c).appendIndexAfter i) (mkConst ``Nat) (lit x)
    i := i + 1
  let (rg, p₀) ← ((registers nm).run 0).run a
  for h : r in [:rg.size] do
    define (nm ++ (`r).appendIndexAfter r) (mkConst ``Blk) rg[r].2.2
  let (k, p₁) ← (nx.run p₀).run a
  let mut p := p₁
  for j in [:k] do
    let ((N, l, e, z), p') ← ((part nm rg).run p).run a
    p := p'
    define (nm ++ (`prog).appendIndexAfter j) (mkConst ``LP) l
    let n := nm ++ (`part).appendIndexAfter j
    try
      prove n (isTrue (mkApp4 (mkConst ``testP) N l e z))
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
    catch e =>
      let m ← e.toMessageData.toString
      throwError "the kernel does not accept {n}: {String.ofList (m.toList.take 60)} …"
  if p != a.size then throwError "the text of the run is too long"

/-! ### The parts together -/

/-- The number at the end of the name of a register. -/
def regOf (e : Expr) : MetaM Nat := do
  let .const (.str _ s) _ := e | throwError "no stored register: {e}"
  let some n := ((s.splitOn "_").getLastD "").toNat? | throwError "no number: {e}"
  return n
/-- The value of a literal. -/
def natOf (e : Expr) : MetaM Nat := do
  let .lit (.natVal n) := e | throwError "no literal: {e}"
  return n
/-- The first registers of a part: number, claims, block. -/
partial def envOf (e : Expr) : MetaM (List (Nat × Nat × Nat × Expr)) := do
  unless e.isAppOfArity ``Env.cons 4 do return []
  let a := e.getAppArgs
  return (← regOf a[2]!, ← natOf a[0]!, ← natOf a[1]!, a[2]!) :: (← envOf a[3]!)
/-- The registers at the end of a part: place, number, claims, block. -/
partial def endOf (e : Expr) : MetaM (List (Nat × Nat × Nat × Nat × Expr)) := do
  let a := e.getAppArgs
  if a.size < 4 then throwError "no end of a part: {e}"
  let x := (← natOf a[0]!, ← regOf a[3]!, ← natOf a[1]!, ← natOf a[2]!, a[3]!)
  if e.isAppOfArity ``End.cons 5 then return x :: (← endOf a[4]!) else return [x]

/-- A pair, for types in `Type`. -/
def pairE (A B x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) A B x y
/-- The type of pairs. -/
def prodE (A B : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) A B

/-- See the head of the file. -/
elab "collect_run " nm:ident a:num b:num : command => liftTermElabM do
  let n := (← getCurrNamespace) ++ nm.getId
  let (k, m) := (a.getNat, b.getNat)
  if m < k then throwError "there are only {m} parts"
  let nat := mkConst ``Nat
  let blk := mkConst ``Blk
  let (nn, nb) := (prodE nat nat, prodE nat blk)
  let entry := prodE nat nb
  let partT := mkConst ``PackedSound.Part
  let labT := mkConst ``PackedSound.LabPart
  let row (b D : Nat) (t : Expr) := pairE nat nb (lit b) (pairE nat blk (lit D) t)
  let mut regs : Std.HashMap Nat (Nat × Nat × Expr) := {}
  let mut ps : Array Expr := #[]
  let mut pf : Array Expr := #[]
  for j in [:m] do
    let c := n ++ (`part).appendIndexAfter j
    let some (_, s, _) := (← getConstInfo c).type.eq? | throwError "{c} is not an equation"
    let x := s.getAppArgs
    unless s.isAppOfArity ``testP 4 do throwError "{c} is not about a part"
    let e ← envOf x[2]!
    let z ← endOf x[3]!
    for (r, b, D, t) in e do regs := regs.insert r (b, D, t)
    for (_, r, b, D, t) in z do regs := regs.insert r (b, D, t)
    let e₁ :: es := z.map fun (i, r, _) => pairE nat nat (lit i) (lit r)
      | throwError "{c} has no end"
    ps := ps.push (mkAppN (mkConst ``PackedSound.Part.mk) #[x[0]!,
      mkConst (n ++ (`prog).appendIndexAfter j), ← mkListLit nat (e.map fun x => lit x.1), e₁,
      ← mkListLit nn es])
    pf := pf.push (mkConst c)
  let top := regs.fold (fun m k _ => max m (k + 1)) 0
  let rows := (List.range top).map fun r => match regs[r]? with
    | some (b, D, t) => row b D t
    | none => row 0 0 (mkConst ``Blk.nil)
  let T := mkConst (n ++ `table)
  define (n ++ `table) (mkConst ``PackedSound.Table) (← mkListLit entry rows)
  let lab := (List.range (m - k)).map fun i => mkApp3 (mkConst ``PackedSound.LabPart.mk) ps[k + i]!
    (mkConst (n ++ (`start).appendIndexAfter (k + i)))
    (mkConst (n ++ (`tags).appendIndexAfter (k + i)))
  let listT (A : Expr) := mkApp (mkConst ``List [0]) A
  define (n ++ `parts) (listT partT) (← mkListLit partT (ps.toList.take k))
  define (n ++ `labels) (listT labT) (← mkListLit labT lab)
  -- the conjunction of the theorems on the parts
  let chain (l : List (Expr × Expr)) : Expr := Id.run do
    let mut v := mkConst ``True.intro
    let mut rest := mkApp (mkConst ``List.nil [0]) partT
    for (p, h) in l.reverse do
      let f (c : Name) := mkApp (mkConst c) p
      let A := isTrue (mkApp4 (mkConst ``testP) (f ``PackedSound.Part.N)
        (f ``PackedSound.Part.prog)
        (mkApp2 (mkConst ``PackedSound.envOf) T (f ``PackedSound.Part.start))
        (mkApp3 (mkConst ``PackedSound.endOf) T (f ``PackedSound.Part.first)
          (f ``PackedSound.Part.ends)))
      v := mkApp4 (mkConst ``And.intro) A (mkApp2 (mkConst ``PackedSound.Tested) T rest) h v
      rest := mkApp3 (mkConst ``List.cons [0]) partT p rest
    return v
  let both := (ps.zip pf).toList
  let tested := mkApp (mkConst ``PackedSound.Tested) T
  prove (n ++ `tested) (mkApp tested (mkConst (n ++ `parts))) (chain (both.take k))
  prove (n ++ `labels_tested) (mkApp tested (mkApp4 (mkConst ``List.map [0, 0]) labT partT
    (mkConst ``PackedSound.LabPart.part) (mkConst (n ++ `labels)))) (chain (both.drop k))
  -- the entries of the table
  let refl (A x y : Expr) := (mkApp3 (mkConst ``Eq [1]) A x y, mkApp2 (mkConst ``Eq.refl [1]) A y)
  let unit := row 1 0 (mkApp4 (mkConst ``Blk.cons) (lit 0) (lit 1) (lit 1) (mkConst ``Blk.nil))
  let (s, v) := refl entry (mkApp2 (mkConst ``PackedSound.Table.reg) T (lit 0)) unit
  prove (n ++ `reg_zero) s v
  let snd (A B x : Expr) := mkApp3 (mkConst ``Prod.snd [0, 0]) A B x
  for r in [:top] do
    if let some (_, _, t) := regs[r]? then
      let x := mkApp2 (mkConst ``PackedSound.Table.reg) T (mkNatLit r)
      let (s, v) := refl blk (snd nat blk (snd nat nb x)) t
      prove (n ++ (`entry).appendIndexAfter r) s v

end QED.FourLoop.LineTrace.PackedTest.Text
