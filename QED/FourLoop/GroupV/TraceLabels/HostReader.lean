/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedReader
public import QED.FourLoop.GroupV.TraceLabels.FactorRegister
public meta import QED.FourLoop.LineTrace.PackedReader
public meta import Lean.Elab.Command

/-! # The reader for the sum over a host

* `factor_register N E F` makes the register `N` of the factor with the run `F`: the theorem `N.run`
  says that the number of the register belongs to the list `F.target`, with the factor `2 ^ E`;
* `host_run N (b D R) … r"…" r"…"` reads the sum over a host: `R` is the register `N.r_1`, …, with
  the claims `b`, `D`; the first text has the program with its hints, the second one the long
  numbers. A sum in several parts has partial sums: they follow the registers `R` and stand in the
  text. The command adds the parts and the table as `trace_text` and `collect_run` do.

Nothing here is trusted: each definition and each theorem goes through the kernel. If the kernel
refuses a test, the command fails. A command that succeeds prints nothing. -/

public meta section

namespace QED.FourLoop.LineTrace.PackedTest.Text
open Lean Meta Elab Command

/-- A list as a term, read into an array. -/
partial def arrayOf {α} (f : Expr → MetaM α) (e : Expr) (a : Array α := #[]) : MetaM (Array α) := do
  if e.isAppOfArity ``List.nil 1 then return a
  unless e.isAppOfArity ``List.cons 3 do throwError "no list: {e}"
  arrayOf f e.appArg! (a.push (← f e.appFn!.appArg!))
/-- A coefficient. -/
def coeffOf (e : Expr) : MetaM Int := do
  let n ← natOf e.appArg!
  if e.isAppOfArity ``Int.ofNat 1 then return Int.ofNat n
  if e.isAppOfArity ``Int.negSucc 1 then return Int.negSucc n
  throwError "no coefficient: {e}"
/-- The coefficients of a run: digits, digits, polynomial. A long list is stored in pieces. -/
partial def coeffsOf (e : Expr) : MetaM (Array (Nat × Array (Nat × Array Int))) := do
  if e.isAppOfArity ``LineTrace.glue 2 then
    return (← arrayOf coeffsOf e.appArg!).foldl (· ++ ·) #[]
  arrayOf (fun g => return (← natOf g.appFn!.appArg!, ← arrayOf (fun u =>
    return (← natOf u.appFn!.appArg!, ← arrayOf coeffOf u.appArg!)) g.appArg!)) e
/-- The digits of `c` at the places of `J` and their sum. -/
def digitsAt (J : List Nat) (c : Nat) : Nat × Nat := Id.run do
  let mut c := c
  let mut y := 0
  let mut s := 0
  for p in J do
    y := y + c % 16 * p
    s := s + c % 16
    c := c / 16
  return (y, s)
/-- The numbers `a` one after the other, each with 296 bits. -/
partial def joinAll (a : Array Nat) (l r : Nat) : Nat :=
  if r ≤ l then 0 else if r = l + 1 then a[l]! else
    let m := (l + r) / 2
    joinAll a l m + joinAll a m r <<< (296 * (m - l))
/-- The number of the register, as the kernel computes it in `okRun`. -/
def lanesOf (E : Nat) (K J : List Nat) (T : Array (Nat × Array (Nat × Array Int))) :
    Nat × Nat := Id.run do
  let M : Nat := 1 <<< 217
  let mut a : Array Nat := #[]
  for (k, es) in T do
    let (y, s) := digitsAt K k
    for (c, p) in es do
      let (y', s') := digitsAt J c
      let v : Int := p.foldr (fun x r => x + 2147483652 * r) 0
      a := a.push ((y + y') * M + (((2 : Int) ^ (E - (s + s')) * v) % (M : Int)).toNat)
  let b := a.reverse
  return (b.size, joinAll b 0 b.size)

/-- A list of numbers as a term. -/
def natList (l : List Nat) : Expr :=
  l.foldr (fun a t => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (lit a) t)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
/-- A list of numbers, computed by the kernel. -/
partial def natsOf (e : Expr) : MetaM (List Nat) := do
  let w (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  let e ← w e
  if e.isAppOfArity ``List.cons 3 then
    return (← natOf (← w e.appFn!.appArg!)) :: (← natsOf e.appArg!)
  return []

/-- The theorem `n`: the test `a` is passed. A refusal names the test, without its long numbers. -/
def proveTest (n : Name) (a : Expr) : CoreM Unit := do
  try
    prove n (isTrue a) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  catch e =>
    let m ← e.toMessageData.toString
    throwError "the kernel does not accept {n}: {String.ofList (m.toList.take 60)} …"

/-- See the head of the file. -/
elab "factor_register " nm:ident E:num f:ident : command => liftTermElabM do
  let n := (← getCurrNamespace) ++ nm.getId
  let T ← resolveGlobalConstNoOverload (mkIdent (f.getId ++ `target))
  let L ← resolveGlobalConstNoOverload (mkIdent (f.getId ++ `lay))
  let some v := (← getConstInfo T).value? | throwError "no coefficients"
  let K ← natsOf (mkApp (mkConst ``PackedSound.placesOf) (mkApp (mkConst ``Lay.K) (mkConst L)))
  let J ← natsOf (mkApp (mkConst ``PackedSound.placesOf)
    (mkApp (mkConst ``PackedSound.restOf) (mkConst L)))
  let (m, x) := lanesOf E.getNat K J (← coeffsOf v)
  define n (mkConst ``Blk) (mkApp4 (mkConst ``Blk.cons) (lit 0) (lit m) (lit x) (mkConst ``Blk.nil))
  proveTest (n ++ `run) (mkAppN (mkConst ``PackedSound.okRun)
    #[lit E.getNat, natList K, natList J, mkConst T, lit x])

/-- A register with its claims. -/
syntax claimed := "(" num num ident ")"
/-- See the head of the file. -/
elab "host_run " nm:ident rs:claimed* s:str t:str : command => liftTermElabM do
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
  let mut rg : Array (Nat × Nat × Expr) := #[]
  for r in rs do
    let `(claimed| ($b:num $D:num $R:ident)) := r | throwError "no register"
    rg := rg.push (b.getNat, D.getNat, mkConst (← resolveGlobalConstNoOverload R))
  let (own, p₀) ← ((registers nm).run 0).run a
  rg := rg ++ own
  for h : r in [:rg.size] do
    define (nm ++ (`r).appendIndexAfter r) (mkConst ``Blk) rg[r].2.2
  let (k, p₁) ← (nx.run p₀).run a
  let mut p := p₁
  let nat := mkConst ``Nat
  let blk := mkConst ``Blk
  let (nn, nb) := (prodE nat nat, prodE nat blk)
  let entry := prodE nat nb
  let partT := mkConst ``PackedSound.Part
  let row (b D : Nat) (t : Expr) := pairE nat nb (lit b) (pairE nat blk (lit D) t)
  let mut ps : Array Expr := #[]
  for j in [:k] do
    let ((N, l, e, z), p') ← ((part nm rg).run p).run a
    p := p'
    define (nm ++ (`prog).appendIndexAfter j) (mkConst ``LP) l
    proveTest (nm ++ (`part).appendIndexAfter j) (mkApp4 (mkConst ``testP) N l e z)
    let e₁ :: es := (← endOf z).map fun (i, r, _) => pairE nat nat (lit i) (lit r)
      | throwError "no end"
    ps := ps.push (mkAppN (mkConst ``PackedSound.Part.mk) #[N,
      mkConst (nm ++ (`prog).appendIndexAfter j),
      ← mkListLit nat ((← envOf e).map fun x => lit x.1), e₁, ← mkListLit nn es])
  if p != a.size then throwError "the text of the run is too long"
  let T := mkConst (nm ++ `table)
  define (nm ++ `table) (mkConst ``PackedSound.Table)
    (← mkListLit entry (List.ofFn fun i : Fin rg.size =>
      row rg[i].1 rg[i].2.1 (mkConst (nm ++ (`r).appendIndexAfter i.val))))
  define (nm ++ `parts) (mkApp (mkConst ``List [0]) partT) (← mkListLit partT ps.toList)
  let mut v := mkConst ``True.intro
  let mut rest := mkApp (mkConst ``List.nil [0]) partT
  for j in (List.range k).reverse do
    let q := ps[j]!
    let f (c : Name) := mkApp (mkConst c) q
    let A := isTrue (mkApp4 (mkConst ``testP) (f ``PackedSound.Part.N) (f ``PackedSound.Part.prog)
      (mkApp2 (mkConst ``PackedSound.envOf) T (f ``PackedSound.Part.start))
      (mkApp3 (mkConst ``PackedSound.endOf) T (f ``PackedSound.Part.first)
        (f ``PackedSound.Part.ends)))
    v := mkApp4 (mkConst ``And.intro) A (mkApp2 (mkConst ``PackedSound.Tested) T rest)
      (mkConst (nm ++ (`part).appendIndexAfter j)) v
    rest := mkApp3 (mkConst ``List.cons [0]) partT q rest
  prove (nm ++ `tested) (mkApp2 (mkConst ``PackedSound.Tested) T (mkConst (nm ++ `parts))) v

end QED.FourLoop.LineTrace.PackedTest.Text
