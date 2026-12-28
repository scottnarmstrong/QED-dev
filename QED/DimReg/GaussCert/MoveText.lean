/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MapText
public meta import QED.DimReg.GaussCert.MapText
public import QED.DimReg.GaussCert.MoveRows
public meta import QED.DimReg.GaussCert.MoveRows

/-!
# Tables of moves from a short text

The text of a table has the numbers of the changes in a list, each followed by the powers of the
numerators which are needed for it. The functions of this file compute the leaves. Nothing has to
be trusted here: `MTab.ok` tests the result.

* `moveTab N ms s`: the table of the text `s` for the changes `ms`. The text consists of words. A
  number is the number of a change in `ms`, counted from `0`. A word of letters has the letter `a`
  once for each power of the variable `0`, the letter `b` for the variable `1`, and so on; the word
  `-` stands for no numerators. After a `/` there can be a second word of letters, for the term
  which can be the label itself; without it the powers are the same.
  The changes and their words are counted from `0` in the order of the text. With `2 ^ n` the
  smallest power of two which is at least the number of changes, the word `j` of the change `i` has
  the number `i + 2 ^ n * j` in the table;
* `moves% t`: the value of `t : MTab` as a term with numerals.
-/

@[expose] public section

namespace QED.DimReg.GaussCert

open QED.Algebra.RowCert

/-- The powers of a word. -/
def powsOf (w : String) : ℕ :=
  bif w == "-" then 0 else (w.toList.map fun c => 16 ^ (c.toNat - 97)).sum

/-- The leaf for the powers `w`; the term with the lowering `e` can be the label itself. -/
def mkLeaf (N : ℕ) (m : Chg) (w e : ℕ) : Leaf :=
  let r := digSum N w
  let T := linT (expn m.fs w)
  let z := selfT e T
  { w := w, c := DigC.make ((N + 1) / 2) (N / 2) (m.ls.map Prod.fst) w r, e := e
    a := wordZ (m.D ^ r) 0, a' := wordZ (-z.1) (-z.2), a'' := wordZ (m.D ^ r - z.1) (-z.2)
    t := (T.filter fun u => u.1 != e).foldr
      (fun u t => .lin u.1 (wordZ (-u.2.1) (-u.2.2)) t) .nil }

/-- The entries of `shiftDigs`: one for each distance of the numbers of the lines. -/
def mkG (ls : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  ((ls.map fun p => (p.1 - p.2, p.2 - p.1)).eraseDups).map fun d =>
    (((ls.filter fun p => (p.1 - p.2, p.2 - p.1) == d).map fun p => 15 * 16 ^ p.1).sum,
      4 * d.2, 4 * d.1)

/-- The members at the places `s`, `s + 2`, ... -/
def halfL {α : Type} (s : ℕ) (l : List α) : List α :=
  (l.zipIdx.filter fun u => u.2 % 2 == s).map Prod.fst

/-- The smallest `n` with `k ≤ 2 ^ n`. -/
def lvl (k : ℕ) : ℕ := Nat.clog 2 k

/-- The tree of a list with at most `2 ^ n` leaves. -/
def leafTree : ℕ → List Leaf → LTab
  | _, [] => .nil
  | 0, l :: _ => .leaf l
  | n + 1, l => .nd (leafTree n (halfL 0 l)) (leafTree n (halfL 1 l))

/-- The tree of a list with at most `2 ^ n` changes. -/
def mapTree : ℕ → List MoveMap → MTab
  | _, [] => .nil
  | 0, M :: _ => .mp M
  | n + 1, l => .nd (mapTree n (halfL 0 l)) (mapTree n (halfL 1 l))

/-- The rows of the change with the number `i` for the words `ws`. -/
def mkMove (N : ℕ) (ms : List Chg) (i : ℕ) (ws : List String) : MoveMap :=
  let m := ms.getD i ⟨0, 0, [], [], [], 0, [], 0, []⟩
  { i := i, F := (m.k + 1) * 16 ^ N
    C := 16 ^ N + (m.k' * 16 ^ N + packD N fun b =>
      bif (m.ls.map Prod.snd).contains b then 0 else 6)
    G := mkG m.ls
    c := LineC.make N (m.ls.map Prod.fst)
    t := leafTree (lvl ws.length) (ws.map fun w => match w.splitOn "/" with
      | [a, b] => mkLeaf N m (powsOf a) (powsOf b)
      | _ => mkLeaf N m (powsOf w) (powsOf w)) }

/-- **The table of a text.** -/
def moveTab (N : ℕ) (ms : List Chg) (s : String) : MTab :=
  let ws := ((s.map fun c => if c = '\n' then ' ' else c).splitOn " ").filter fun w => w != ""
  let step (w : String) (z : List String × List (ℕ × List String)) :=
    match w.toNat? with
    | some i => ([], (i, z.1) :: z.2)
    | none => (w :: z.1, z.2)
  let l := (ws.foldr step ([], [])).2
  mapTree (lvl l.length) (l.map fun u => mkMove N ms u.1 u.2)

end QED.DimReg.GaussCert

end

public meta section

namespace QED.DimReg.GaussCert

open Lean Elab Term Meta

/-- Terms with their numerals. -/
def termsE : QED.Algebra.RowCert.Terms → Expr
  | .nil => Lean.mkConst ``QED.Algebra.RowCert.Terms.nil
  | .lin s a r => mkApp3 (Lean.mkConst ``QED.Algebra.RowCert.Terms.lin) (natE s) (natE a)
      (termsE r)
  | .pw s a k r => mkApp4 (Lean.mkConst ``QED.Algebra.RowCert.Terms.pw) (natE s) (natE a) (natE k)
      (termsE r)

/-- A leaf as a term. -/
def leafE (l : Leaf) : Expr :=
  let c := l.c
  mkAppN (Lean.mkConst ``Leaf.mk) #[natE l.w,
    mkAppN (Lean.mkConst ``DigC.mk) (#[c.f, c.m, c.hi, c.lo, c.f', c.m', c.hi', c.lo'].map natE),
    natE l.e, natE l.a, natE l.a', natE l.a'', termsE l.t]

/-- The leaves of a change as a term. -/
def ltabE : LTab → Expr
  | .nil => Lean.mkConst ``LTab.nil
  | .leaf l => mkApp (Lean.mkConst ``LTab.leaf) (leafE l)
  | .nd l r => mkApp2 (Lean.mkConst ``LTab.nd) (ltabE l) (ltabE r)

/-- A table as a term. -/
def mtabE : MTab → Expr
  | .nil => Lean.mkConst ``MTab.nil
  | .mp M =>
    let n := Lean.mkConst ``Nat
    let nn := prodE n n
    mkApp (Lean.mkConst ``MTab.mp) (mkAppN (Lean.mkConst ``MoveMap.mk) #[natE M.i, natE M.F,
      natE M.C, listE (prodE n nn) (M.G.map fun g =>
        pairE n nn (natE g.1) (pairE n n (natE g.2.1) (natE g.2.2))),
      mkAppN (Lean.mkConst ``LineC.mk) (#[M.c.f, M.c.m, M.c.h, M.c.q, M.c.z, M.c.f', M.c.m',
        M.c.h', M.c.q', M.c.z', M.c.u].map natE), ltabE M.t])
  | .nd l r => mkApp2 (Lean.mkConst ``MTab.nd) (mtabE l) (mtabE r)

/-- `moves% t`: the value of the table `t : MTab`, written with numerals. -/
syntax (name := movesLit) "moves% " term : term

/-- The elaborator of `moves%`. -/
@[term_elab movesLit] unsafe def elabMoves : TermElab := fun s _ => do
  return mtabE (← evalAs MTab (Lean.mkConst ``MTab) s[1])

end QED.DimReg.GaussCert

end
