/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedTables
public import QED.FourLoop.LoopB.SolvedSystemText
public meta import QED.FourLoop.LoopB.SolvedSystemText

/-!
# The data of a solution with several tables

The commands of this file write the relations, the groups and the rows of the matrix for relations
from several tables of certificates. The expressions come from the commands `solved_base` and
`solved_trees` of `SolvedTreeText.lean`. There the further columns are the derivatives of the
common list. Nothing has to be trusted here: the tests compare the data with the certificates.

* `solved_data T S`: the definition `S : GroupData` for the expressions of `T`. The constant of a
  denominator may be the value of another factor at `2 ^ B`;
* `solved_columns A T h`: the function `A.col` from the columns of a table to those of the
  solution. The theorem `h` is a `Portion` of the common list, with the numbers of the functions
  given by one numeral or by `portion_self`. Then `A.portion` is this theorem;
* `solved_packed C T "…"`: relations `C.c0`, `C.c1`, … which are not from one certificate. The
  words of a relation are `;i a=p a=p …`: its number and its columns in the solution with their
  polynomials. The relations of one text have the same box, and a range of a group must not have
  relations of two texts. The function `C.col` is the identity;
* `solved_family F T A V "…" A' V' "…" …`: the table `F.rel` of the relations with the
  certificates `V.n` in the columns `A.col`, then of those with `V'.n` in `A'.col`, and so on. A
  certificate for a derivative gives a relation with this derivative. The function `F.sel` gives
  the columns for the number of a relation, and the theorem `F.sel0` says that this is `A.col` for
  the relations of the first part, and so on;
* `solved_limits F T U nm a k`: **the relations `a, …, a + k - 1` of one part tend to zero**, as a
  consequence of the theorems `n_vanishes`. The common list has the values `U`. If a certificate
  has a condition for the points that are left out, then the theorem has this condition;
* `solved_part_group F T S G a k a' k' …`: the data `G` of the group with the relations
  `a, …, a + k - 1` and `a', …, a' + k' - 1` and so on, and the theorems `G.lam_ok`, `G.sums0`,
  `G.sums1`, …. The relations of each of these ranges belong to one part;
* `solved_part_ders F T S E G a k a' k' …`: the same for the equations `E.eq` and the theorems
  `G.ders0`, `G.ders1`, …;
* `solved_part_matrix F T x p`: the rows `F.r` of the matrix;
* `solved_part_rows F T S x p k`: the theorems `F.rows_ok0`, …, that they pass their test, for
  ranges of at most `k` relations.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text.Solved

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage

/-- See the head of the file. -/
elab "solved_data " T:ident S:ident : command => liftCoreM do
  let (T, z) ← readBase T
  let S := (← getCurrNamespace) ++ S.getId
  let mut a : Array (Pol × ℕ × ℕ) := #[]
  for j in [0:z[2]!] do
    let (e, c, d, s) ← readInfo T j
    a := a.push (digitsAt z[3]! (powersAt z[3]! e * c), d, s)
  let n := mkConst ``Nat
  let den ← tabTerm (S ++ `denTab) (prodE n n) (pairN (0, 0)) (a.map fun x =>
    pairN (partsAt z[3]! x.1))
  let s ← tabTerm (S ++ `sTab) n (natE 0) (a.map fun x => natE x.2.2)
  let ent ← tabTerm (S ++ `entTab) (mkConst ``SExp) (sexpTerm #[])
    ((Array.range z[2]!).map fun j => mkConst (T ++ .mkSimple s!"e{j}"))
  let k := a.foldl (fun k x => max k (max x.1.size x.2.1)) 0 + 24
  addDef S (mkConst ``GroupData) (mkAppN (mkConst ``GroupData.mk) #[natE z[1]!, natE z[2]!,
    natE z[3]!, natE z[4]!, natE k, digTerm (a.map (·.1.size)), den, digTerm (a.map (·.2.1)), s,
    ent])

/-! ### The columns of the tables -/

/-- The arguments `K K' S N S' N' s` of a statement `Portion S N S' N' s`. -/
def portionArgs (h : Name) : CoreM (Array Expr) := do
  let some c := (← getEnv).find? h | throwError "unknown theorem {h}"
  let (``Portion, a) := c.type.getAppFnArgs | throwError "{h} is not a portion"
  return a

/-- The numbers `K K' N N'` of a portion, and its function. -/
def sizesOf (h : Name) : MetaM (ℕ × ℕ × ℕ × ℕ × (ℕ → ℕ)) := do
  let a ← portionArgs h
  let num (e : Expr) : MetaM ℕ := do natOf (← Meta.whnf e)
  let (K, K', N, N') := (← num a[0]!, ← num a[1]!, ← num a[3]!, ← num a[5]!)
  let s : ℕ → ℕ ← match a[6]! with
    | .lam _ _ (.bvar 0) _ => pure id
    | e => do
      let (``digit16, #[m]) := e.getAppFnArgs | throwError "the numbers are not one numeral"
      let m ← natOf m
      pure fun i => (m >>> (16 * i)) % 65536
  return (K, K', N, N', s)

/-- See the head of the file. -/
elab "solved_columns " A:ident T:ident h:ident : command => liftTermElabM do
  let (T, z) ← readBase T
  let A := (← getCurrNamespace) ++ A.getId
  let h ← realizeGlobalConstNoOverload h
  let (K, K', N, N', s) : ℕ × ℕ × ℕ × ℕ × (ℕ → ℕ) ← sizesOf h
  if K' != z[0]! then throwError "the common list has {K'} functions, and not {z[0]!}"
  let col ← digRead K' (← valOf (T ++ `col))
  let back ← digRead (z[1]! + z[2]!) (← valOf (T ++ `back))
  let D : ℕ := (back.filter (K' ≤ ·)).size
  if D != 0 && D != N' then throwError "the common list has {N'} derivatives, and not {D}"
  let away := 65535
  let a := (Array.range K).map fun c => if s c < K' then col[s c]! else away
  let b := (Array.range N).map fun c => if s c < D then z[1]! - D + s c else away
  addDef (A ++ `col) (natFun (mkConst ``Nat)) (digTerm (a ++ b))
  addDef (A ++ `size) (mkConst ``Nat) (natE (K + N))
  let some c := (← getEnv).find? h | throwError "unknown theorem"
  addDecl (.thmDecl {
    name := A ++ `portion, levelParams := [], type := c.type, value := mkConst h })

/-- The largest absolute value of a coefficient. -/
def maxCoef (l : Array (ℕ × Pol)) : ℕ :=
  l.foldl (fun c u => u.2.foldl (fun c a => max c a.natAbs) c) 0

/-- See the head of the file. -/
elab "solved_packed " C:ident T:ident s:str : command => liftCoreM do
  let (_, z) ← readBase T
  let C := (← getCurrNamespace) ++ C.getId
  let n := mkConst ``Nat
  if !(← getEnv).contains (C ++ `col) then
    addDef (C ++ `col) (natFun n) (mkLambda `c .default n (mkBVar 0))
    addDef (C ++ `size) n (natE (z[1]! + z[2]!))
  let rs ← (entriesText [s.getString]).mapM fun e => do
    let #[w] := e | throwErrorAt s "wrong words"
    return (w[0]!.toNat!, ← (w.extract 1 w.size).mapM (pairOf "="))
  -- the box of all relations of the text
  let D := rs.foldl (fun d r => r.2.foldl (fun d u => max d u.2.size) d) 1
  let H := Nat.clog 2 (rs.foldl (fun c r => max c (maxCoef r.2)) 1 + 1) + 2
  for (i, l) in rs do
    let v := l.toList.map fun (a, p) =>
      let g := (Array.range D).foldl (fun g i =>
        g + ((p.getD i 0 + 2 ^ (H - 1) : ℤ).toNat <<< (H * i))) 0
      pairN (a, g <<< 64)
    addDef (C ++ .mkSimple s!"c{i}") (mkConst ``GroupData.PackedRel)
      (relTerm ⟨#[], #[H, H, D, D, 1], 0, listE (prodE n n) v⟩)
  logInfo m!"{rs.size} relations"

/-! ### The relations -/

/-- A part of a family: the columns, the table of the certificates, the first number, and the
names. -/
structure Part where
  /-- The name of the columns. -/
  A : Name
  /-- The name of the table. -/
  V : Name
  /-- The first number. -/
  a : ℕ
  /-- The names of the certificates. -/
  ns : Array String
  deriving Inhabited

/-- The relation `V.n`, and the number of the coefficients in its box. -/
def readAny (V : Name) (col : Array ℕ) (n : String) : CoreM (Rel × ℕ) := do
  let c := V ++ .mkSimple n
  let some ci := (← getEnv).find? c | throwError "there is no relation {c}"
  if ci.type.isConstOf ``GroupData.PackedRel then
    let (``GroupData.PackedRel.mk, #[P, _, l]) := (← valOf c).getAppFnArgs
      | throwError "{c} is not a relation"
    let P ← P.getAppArgs.mapM fun e => natOf e
    let l ← (← listOf l).toArray.mapM fun b => do
      let (``Prod.mk, #[_, _, a, g]) := b.getAppFnArgs | throwError "wrong entry in {c}"
      let g := (← natOf g) >>> 64
      let mut p : Pol := #[]
      for i in [0:P[2]!] do
        p := p.push (((g >>> (P[0]! * i)) % 2 ^ P[1]! : ℕ) - 2 ^ (P[1]! - 1) : ℤ)
      while p.back? == some 0 do p := p.pop
      return (← natOf a, p)
    return (⟨l, P, 0, mkApp (mkConst ``GroupData.PackedRel.v) (mkConst c)⟩, P[2]!)
  let box ← readBox V
  return (← withOwn V col n (← readRel V box col n), box[2]!)

/-- The columns `A.col`; for relations in the columns of the solution this is empty. -/
def readCols (A : Name) : CoreM (Array ℕ) := do
  match ← valOf (A ++ `col) with
  | .lam .. => return #[]
  | e => digRead (← natOf (mkConst (A ++ `size))) e

/-- The parts of the family `F`. -/
def readParts (F : Name) : CoreM (Array Part) := do
  ((← textOf (F ++ `parts)).splitOn ";").toArray.mapM fun s => do
    let A :: V :: a :: ns := s.splitOn " " | throwError "wrong parts of {F}"
    return ⟨A.toName, V.toName, a.toNat!, ns.toArray⟩

/-- The part with the relations `a, …, a + k - 1`. -/
def partOf (ps : Array Part) (a k : ℕ) : CoreM (ℕ × Part) := do
  for (p, i) in ps.zipIdx do
    if p.a ≤ a && a + k ≤ p.a + p.ns.size then return (i, p)
  throwError "the relations {a}, …, {a + k - 1} are not in one part"

/-- The full name of a family. -/
def familyName (F : Ident) : CoreM Name := do
  return (← realizeGlobalConstNoOverload (mkIdentFrom F (F.getId ++ `parts))).getPrefix

/-- See the head of the file. -/
syntax "solved_family " ident ident (ident ident str)+ : command

elab_rules : command
  | `(solved_family $F $T $[$A $V $s]*) => do
    let ps ← liftCoreM do
      let _ ← readBase T
      let F := (← getCurrNamespace) ++ F.getId
      let mut ps : Array Part := #[]
      let mut rs : Array Expr := #[]
      for ((A, V), s) in (A.zip V).zip s do
        let A := (← realizeGlobalConstNoOverload (mkIdentFrom A (A.getId ++ `col))).getPrefix
        let col ← readCols A
        let ns := (relNames s.getString).toArray
        let V ← do
          if col.isEmpty then pure A else realizeGlobalConstNoOverload V
        ps := ps.push ⟨A, V, rs.size, ns⟩
        for n in ns do rs := rs.push (relTerm (← readAny V col n).1)
      let r := mkConst ``GroupData.PackedRel
      let x := relTerm ⟨#[], #[0, 0, 0, 0, 0], 0, listE (prodE (mkConst ``Nat) (mkConst ``Nat)) []⟩
      addDef (F ++ `rel) (natFun r) (← tabTerm (F ++ `relTab) r x rs)
      addDef (F ++ `parts) (mkConst ``String) (mkStrLit (";".intercalate (ps.toList.map fun p =>
        " ".intercalate (p.A.toString :: p.V.toString :: toString p.a :: p.ns.toList))))
      logInfo m!"{rs.size} relations"
      return ps
    let id (x : Name) := mkIdentFrom F (F.getId ++ x)
    let num (n : ℕ) := Syntax.mkNumLit (toString n)
    let col (p : Part) := mkIdentFrom F (p.A ++ `col)
    let mut f : Lean.Term ← `(fun c => c)
    for p in ps.reverse do f ← `(if i < $(num (p.a + p.ns.size)) then $(col p) else $f)
    elabCommand (← `(/-- The columns for the relation `i`. -/
      noncomputable def $(id `sel) (i : ℕ) : ℕ → ℕ := $f))
    for (p, k) in ps.zipIdx do
      let mut s : Array (TSyntax `tactic) := #[]
      for _ in [0:k] do s := s.push (← `(tactic| rw [ite_eq_right (by omega)]))
      s := s.push (← `(tactic| rw [ite_eq_left h2]))
      elabCommand (← `(theorem $(id (.mkSimple s!"sel{k}")) : ∀ i, $(num p.a) ≤ i →
        i < $(num (p.a + p.ns.size)) → $(id `sel) i = $(col p) := by
          intro i h1 h2
          unfold $(id `sel)
          $[$s:tactic]*))

/-- See the head of the file. -/
elab "solved_limits " F:ident T:ident U:ident nm:ident a:num k:num : command => liftCoreM do
  let (T, _) ← readBase T
  let F ← familyName F
  let U ← realizeGlobalConstNoOverload U
  let (a, k) := (a.getNat, k.getNat)
  let (_, P) ← partOf (← readParts F) a k
  let some hp := (← getEnv).find? (P.A ++ `portion) | throwError "{P.A} has no portion"
  let ar := hp.type.getAppArgs
  let (δ, back) := (mkConst (P.A ++ `col), mkConst (T ++ `back))
  let nat := mkConst ``Nat
  let real := mkConst ``Real
  let fin := mkApp (mkConst ``Finset [.zero]) real
  -- the condition of the certificates, if there is one; it depends on the set of points
  let mut cond : Option Expr := none
  let mut has : Array Bool := #[]
  for i in [a:a + k] do
    let h := P.V.getPrefix ++ .mkSimple s!"{P.ns[i - P.a]!}_vanishes"
    let some ci := (← getEnv).find? h | throwError "there is no theorem {h}"
    let .forallE _ _ b _ := ci.type | throwError "{h} has no set of points"
    match b with
    | .forallE _ c _ .default =>
      if cond.any (· != c) then throwError "{h} has another condition"
      cond := some c
      has := has.push true
    | _ => has := has.push false
  -- the variable of the set of points, below `d` further variables
  let up := if cond.isSome then 1 else 0
  let W (d : ℕ) := mkLambda `d .default real (mkLambda `x .default real (mkLambda `c .default nat
    (mkAppN (mkConst U) #[mkBVar 2, mkBVar 1, mkApp back (mkBVar 0)]))) |>.liftLooseBVars 0 d
  let p (d : ℕ) := mkLambda `i .default nat (mkApp3 (mkConst ``Form.Vanishes) (mkBVar (d + 1))
    (W 0)
    (mkApp2 (mkConst ``GroupData.PackedRel.form) δ (mkApp (mkConst (F ++ `rel)) (mkBVar 0))))
  let bad := mkBVar up
  let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let ff := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``false)
  let mut pf := mkApp2 (mkConst ``GroupData.range_nil) (p up) (natE (a + k))
  for j in [0:k] do
    let i := a + k - 1 - j
    let n := P.ns[i - P.a]!
    let c := P.V ++ .mkSimple n
    let h := mkApp (mkConst (P.V.getPrefix ++ .mkSimple s!"{n}_vanishes")) bad
    let h := if has[i - a]! then mkApp h (mkBVar 0) else h
    let r := mkApp (mkConst (F ++ `rel)) (natE i)
    let e := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``GroupData.PackedRel) r
    let v ← valOf c
    let (f, hb) ← if v.isAppOf ``SysCert.mk then do
        let b ← natOf v.getAppArgs[0]!
        if b < (← natOf (mkConst (P.A ++ `size))) then pure (``GroupData.relVanishes_via_own, ff)
          else pure (``GroupData.relVanishes_via, tt)
      else pure (``GroupData.relVanishes_via_ord, tt)
    let q := mkAppN (mkConst f) #[bad, ar[0]!, ar[3]!, ar[1]!, ar[5]!, ar[6]!, δ, back, ar[2]!,
      ar[4]!, mkConst P.V, mkConst (P.A ++ `portion), mkConst c, h, hb, r, e, tt]
    pf := mkAppN (mkConst ``GroupData.range_cons) #[p up, natE i, natE (a + k), q, pf]
  let r := mkApp3 (mkConst ``Passage.Range) (p up) (natE a) (natE (a + k))
  let (type, value) := match cond with
    | some c => (mkForall `hh .default c r, mkLambda `hh .default c pf)
    | none => (r, pf)
  addDecl (.thmDecl {
    name := (← getCurrNamespace) ++ nm.getId, levelParams := []
    type := mkForall `bad .implicit fin type, value := mkLambda `bad .implicit fin value })

/-! ### The groups -/

/-- The ranges `a k a' k' …` as pairs. -/
def rangesOf (a : Array (TSyntax `num)) : CoreM (Array (ℕ × ℕ)) := do
  if a.size % 2 != 0 then throwError "each range has two numbers"
  return (Array.range (a.size / 2)).map fun i => (a[2 * i]!.getNat, a[2 * i + 1]!.getNat)

/-- Writes the data `G` for the relations of the ranges. The results are the full names of `S` and
of the family, and for each range its columns and a number `c`, so that all coefficients are below
`2 ^ c`. -/
def writeParts (F T S G : Ident) (l : Array (ℕ × ℕ)) :
    CoreM (Name × Name × Array (Name × ℕ)) := do
  let (T, z) ← readBase T
  let F ← familyName F
  let S ← realizeGlobalConstNoOverload S
  let ps ← readParts F
  let mut rs : Array Rel := #[]
  let mut D := 0
  let mut cs : Array (Name × ℕ) := #[]
  for (a, k) in l do
    let (_, P) ← partOf ps a k
    let col ← readCols P.A
    let mut m := 1
    for n in P.ns.extract (a - P.a) (a - P.a + k) do
      let (r, d) ← readAny P.V col n
      rs := rs.push r
      D := max D d
      m := max m (maxCoef r.l)
    cs := cs.push (P.A ++ `col, Nat.clog 2 (m + 1))
  let _ ← writeGroup T z ((← getCurrNamespace) ++ G.getId) D rs
  return (S, F, cs)

/-- See the head of the file. -/
elab "solved_part_group " F:ident T:ident S:ident G:ident l:num+ : command => do
  let l ← liftCoreM (rangesOf l)
  let (S, F, cs) ← liftCoreM (writeParts F T S G l)
  let id (x : Name) := mkIdentFrom G (G.getId ++ x)
  let num (n : ℕ) := Syntax.mkNumLit (toString n)
  let (S, rel) := (mkIdentFrom G S, mkIdentFrom G (F ++ `rel))
  elabCommand (← `(theorem $(id `lam_ok) : ($S).lamOk $G = true := by decide +kernel))
  for (((a, k), δ, c), i) in (l.zip cs).zipIdx do
    elabCommand (← `(theorem $(id (.mkSimple s!"sums{i}")) : GroupData.rangeAll (fun i =>
      ($S).relOkK $G $(mkIdentFrom G δ) (nat_lit $(num c)) i ($rel i)) (nat_lit $(num a))
        (nat_lit $(num k)) = true := by decide +kernel))

/-- See the head of the file. -/
elab "solved_part_ders " F:ident T:ident S:ident E:ident G:ident l:num+ : command => do
  let l ← liftCoreM (rangesOf l)
  let (S, F, cs) ← liftCoreM (writeParts F T S G l)
  let id (x : Name) := mkIdentFrom G (G.getId ++ x)
  let num (n : ℕ) := Syntax.mkNumLit (toString n)
  let (S, rel, eq) := (mkIdentFrom G S, mkIdentFrom G (F ++ `rel), mkIdentFrom E (E.getId ++ `eq))
  elabCommand (← `(theorem $(id `lam_ok) : ($S).lamOk $G = true := by decide +kernel))
  for (((a, k), δ, c), i) in (l.zip cs).zipIdx do
    elabCommand (← `(theorem $(id (.mkSimple s!"ders{i}")) : GroupData.rangeAll (fun i =>
      ($S).derOkK $G $(mkIdentFrom G δ) (nat_lit $(num c)) i ($rel i) ($eq i)) (nat_lit $(num a))
        (nat_lit $(num k)) = true := by decide +kernel))

/-! ### The matrix -/

/-- See the head of the file. -/
elab "solved_part_matrix " F:ident T:ident x:num p:num : command => liftCoreM do
  let (_, z) ← readBase T
  let F ← familyName F
  let n := mkConst ``Nat
  let t := mkApp (mkConst ``List [.zero]) (prodE n n)
  let mut a : Array Expr := #[]
  for P in ← readParts F do
    let col ← readCols P.A
    for c in P.ns do
      let (r, _) ← readAny P.V col c
      let l := (r.l.filter fun u => z[1]! ≤ u.1).map fun u =>
        (u.1 - z[1]!, (u.2.foldr (fun a v => v * (x.getNat : ℤ) + a) 0 % (p.getNat : ℤ)).toNat)
      a := a.push (← defE (F ++ .mkSimple s!"r{a.size}") t
        (listE (prodE n n) (l.toList.map pairN)))
  addDef (F ++ `r) (natFun t) (← tabTerm (F ++ `rTab) t (listE (prodE n n) []) a)
  logInfo m!"{a.size} rows"

/-- See the head of the file. -/
elab "solved_part_rows " F:ident T:ident S:ident x:num p:num k:num : command => do
  -- the ranges with their columns, `c` so that all coefficients are below `2 ^ c`, and the number
  -- of digits in a part
  let l ← liftCoreM do
    let _ ← readBase T
    let mut l : Array (ℕ × ℕ × ℕ × ℕ × Name) := #[]
    for P in ← readParts (← familyName F) do
      let col ← readCols P.A
      for i in [0:(P.ns.size + k.getNat - 1) / k.getNat] do
        let ns := P.ns.extract (k.getNat * i) (k.getNat * (i + 1))
        let mut m := 1
        let mut W := 0
        let mut D := 0
        for n in ns do
          let (r, _) ← readAny P.V col n
          W := if W == 0 then r.P[0]! else min W r.P[0]!
          D := max D r.P[2]!
          m := max m (maxCoef r.l)
        let c := Nat.clog 2 (m + 1)
        let mut d := 0
        while d < D && 2 ^ (c + 1) * (Array.range (d + 1)).foldl (fun s i => s + x.getNat ^ i) 0 +
          x.getNat < 2 ^ W do d := d + 1
        l := l.push (P.a + k.getNat * i, ns.size, c, d, P.A ++ `col)
    return l
  let id (x : Name) := mkIdentFrom F (F.getId ++ x)
  let num (n : ℕ) := Syntax.mkNumLit (toString n)
  for ((a, n, c, d, δ), i) in l.zipIdx do
    elabCommand (← `(theorem $(id (.mkSimple s!"rows_ok{i}")) : GroupData.rangeAll (fun i =>
      ($S).rowOkK (nat_lit $x) (nat_lit $p) (nat_lit $(num c)) (nat_lit $(num d))
        $(mkIdentFrom F δ) i ($(id `rel) i) ($(id `r) i)) (nat_lit $(num a)) (nat_lit $(num n)) =
          true := by decide +kernel))

end QED.FourLoop.LoopB.NumberB.Text.Solved
