/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedSystem
public import QED.FourLoop.LoopB.SolvedGroupText
public meta import QED.FourLoop.LoopB.SolvedGroupText

/-!
# The relations of a solution tend to zero

* `solved_vanish T V U nm a k`: **the relations `a, …, a + k - 1` of the table `T.rel` tend to
  zero** for `d → 4`. The theorem `nm` is a consequence of the theorems `n_vanishes` for the
  certificates `V.n`. The values are those of the certificates, with the columns in the numbers of
  the solution. After them come the derivatives of the certificates `U.n`;
* `solved_ders D V N₀ "…" "…"`: the relations with the certificates `V.n` for the derivatives.
  The first text has the numbers of the columns of these certificates, the second one the names
  `n`. The derivatives have the numbers from `N₀` on. This gives `D.col` and `D.rel`;
* `solved_eqs D "…"`: the equations `D.q0`, `D.q1`, … of the functions. The words of an equation
  are `;i c g a j=p j=p …`: its number, the column of its derivative, the factor, the coefficient
  of the derivative, and the coefficients `p` of the columns `j`;
* `solved_eq_table D n`: the first `n` equations as a function `D.eq`;
* `solved_der_group D T S G V a k`: the data `G` for the equations `a, …, a + k - 1`, and the
  theorem `G.ders` that these equations pass the test `GroupData.derOk`.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text.Solved

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage

/-- See the head of the file. -/
elab "solved_vanish " T:ident V:ident U:ident nm:ident a:num k:num : command => liftCoreM do
  let ns ← getCurrNamespace
  let (T, _) ← readBase T
  let V ← realizeGlobalConstNoOverload V
  let P := V.getPrefix
  let Q := (← realizeGlobalConstNoOverload U).getPrefix
  let (a, k) := (a.getNat, k.getNat)
  let names := ((← textOf (T ++ `names)).splitOn " ").toArray
  if names.size < a + k then throwError "there are {names.size} relations"
  let nat := mkConst ``Nat
  let real := mkConst ``Real
  let (γ, δ) := (mkConst (T ++ `col), mkConst (T ++ `back))
  let (K, N, t) := (mkConst (P ++ `K), mkConst (P ++ `N), mkConst V)
  let value := mkConst (P ++ `value)
  let (value', L) := (mkConst (Q ++ `value), mkConst (Q ++ `K))
  let bad := mkBVar 0
  let val (d : ℕ) := mkLambda `d .default real (mkLambda `x .default real (mkLambda `c .default nat
    (mkAppN (mkConst ``GroupData.joinVal) #[K, value, value', L, mkBVar 2, mkBVar 1,
      mkApp δ (mkBVar 0)]))) |>.liftLooseBVars 0 d
  let p := mkLambda `i .default nat (mkApp3 (mkConst ``Form.Vanishes) (mkBVar 1) (val 0)
    (mkApp2 (mkConst ``GroupData.PackedRel.form) γ (mkApp (mkConst (T ++ `rel)) (mkBVar 0))))
  let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let mut pf := mkApp2 (mkConst ``GroupData.range_nil) p (natE (a + k))
  for j in [0:k] do
    let i := a + k - 1 - j
    let n := names[i]!
    let c := P ++ .mkSimple n
    let c := if (← getEnv).contains c then c else V ++ .mkSimple n
    let some ci := (← getEnv).find? c | throwError "there is no certificate {n}"
    let h := mkApp (mkConst (P ++ .mkSimple s!"{n}_vanishes")) bad
    let r := mkApp (mkConst (T ++ `rel)) (natE i)
    let e := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``GroupData.PackedRel) r
    let f := if ci.type.isConstOf ``OrdCert then ``GroupData.relVanishes_ord
      else ``GroupData.relVanishes
    let q := mkAppN (mkConst f) #[γ, δ, K, N, L, bad, value, value', t, mkConst c, h, tt, r, e,
      tt]
    pf := mkAppN (mkConst ``GroupData.range_cons) #[p, natE i, natE (a + k), q, pf]
  let fin := mkApp (mkConst ``Finset [.zero]) real
  let type := mkForall `bad .implicit fin
    (mkApp3 (mkConst ``Passage.Range) p (natE a) (natE (a + k)))
  addDecl (.thmDecl {
    name := ns ++ nm.getId, levelParams := [], type, value := mkLambda `bad .implicit fin pf })

/-- The relation of a certificate, which begins with its derivative if it has one. -/
def withOwn (V : Name) (col : Array ℕ) (n : String) (r : Rel) : CoreM Rel := do
  let c := V ++ .mkSimple n
  let (``SysCert.mk, #[b, _, _]) := (← valOf c).getAppFnArgs | return r
  let b ← natOf b
  if col.size ≤ b then return r
  let t := prodE (mkConst ``Nat) (mkConst ``Nat)
  let g := mkApp (mkConst ``SysRows.g₀) (mkApp (mkConst ``SysCert.r) (mkConst c))
  return { r with
    l := r.l.push (col[b]!, #[1])
    v := mkApp3 (mkConst ``List.cons [.zero]) t
      (pairE (mkConst ``Nat) (mkConst ``Nat) (mkApp (mkConst ``SysCert.b) (mkConst c)) g) r.v }

/-- See the head of the file. -/
elab "solved_ders " D:ident V:ident N₀:num s:str n:str : command => liftCoreM do
  let D := (← getCurrNamespace) ++ D.getId
  let V ← realizeGlobalConstNoOverload V
  let c := (words s.getString).toArray.map String.toNat!
  let ns := (relNames n.getString).toArray
  let col := c ++ (Array.range ns.size).map (· + N₀.getNat)
  let box ← readBox V
  let rs ← ns.mapM fun n => do withOwn V col n (← readRel V box col n)
  addDef (D ++ `col) (natFun (mkConst ``Nat)) (digTerm col)
  let r := mkConst ``GroupData.PackedRel
  let x := (relTerm ⟨#[], #[0, 0, 0, 0, 0], 0, listE (prodE (mkConst ``Nat) (mkConst ``Nat)) []⟩)
  addDef (D ++ `rel) (natFun r) (← tabTerm (D ++ `relTab) r x (rs.map relTerm))
  addDef (D ++ `sizes) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (natsE [col.size, ns.size])
  addDef (D ++ `names) (mkConst ``String) (mkStrLit (" ".intercalate ns.toList))
  logInfo m!"{ns.size} relations"

/-- An integer as a term without type class instances. -/
def coefTerm (a : ℤ) : Expr :=
  if 0 ≤ a then mkApp (mkConst ``Int.ofNat) (natE a.toNat)
  else mkApp (mkConst ``Int.negSucc) (natE (-a - 1).toNat)

/-- A polynomial as a term. -/
def coefsTerm (p : Pol) : Expr := listE (mkConst ``Int) (p.toList.map coefTerm)

/-- See the head of the file. -/
elab "solved_eqs " D:ident s:str : command => liftCoreM do
  let D := (← getCurrNamespace) ++ D.getId
  let li := mkApp (mkConst ``List [.zero]) (mkConst ``Int)
  let nat := mkConst ``Nat
  let mut k := 0
  for e in entriesText [s.getString] do
    let #[w] := e | throwErrorAt s "wrong words"
    if w.size < 4 then throwErrorAt s "an equation is too short"
    let (g, p) := (polyOf w[2]!, polyOf w[3]!)
    let l ← (w.extract 4 w.size).mapM (pairOf "=")
    let q := D ++ .mkSimple s!"q{w[0]!.toNat!}"
    addDef q (mkConst ``GroupData.Der) (mkAppN (mkConst ``GroupData.Der.mk)
      #[natE w[1]!.toNat!, coefsTerm p, listE (prodE nat li) (l.toList.map fun u =>
        pairE nat li (natE u.1) (coefsTerm u.2)), coefsTerm g])
    k := k + 1
  logInfo m!"{k} equations"

/-- See the head of the file. -/
elab "solved_eq_table " D:ident n:num : command => liftCoreM do
  let D := (← realizeGlobalConstNoOverload (mkIdentFrom D (D.getId ++ `q0))).getPrefix
  let li := mkApp (mkConst ``List [.zero]) (mkConst ``Int)
  let nat := mkConst ``Nat
  let t := mkConst ``GroupData.Der
  let nil := listE (mkConst ``Int) []
  let x := mkAppN (mkConst ``GroupData.Der.mk) #[natE 0, nil, listE (prodE nat li) [], nil]
  addDef (D ++ `eq) (natFun t) (← tabTerm (D ++ `eqTab) t x
    ((Array.range n.getNat).map fun i => mkConst (D ++ .mkSimple s!"q{i}")))

/-- See the head of the file. -/
elab "solved_der_group " D:ident T:ident S:ident G:ident V:ident a:num k:num : command => do
  let (S, D, c) ← liftCoreM do
    let (T, z) ← readBase T
    let S ← realizeGlobalConstNoOverload S
    let V ← realizeGlobalConstNoOverload V
    let D := (← realizeGlobalConstNoOverload (mkIdentFrom D (D.getId ++ `sizes))).getPrefix
    let n ← natOf (← listOf (mkConst (D ++ `sizes)))[0]!
    let col ← digRead n (← valOf (D ++ `col))
    let box ← readBox V
    let ns := ((← textOf (D ++ `names)).splitOn " ").toArray
    let rs ← (ns.extract a.getNat (a.getNat + k.getNat)).mapM fun n => do
      withOwn V col n (← readRel V box col n)
    return (S, D, ← writeGroup T z ((← getCurrNamespace) ++ G.getId) box[2]! rs)
  let id (x : Name) := mkIdentFrom G (G.getId ++ x)
  let (S, D, d, e) := (mkIdentFrom G S, mkIdentFrom G (D ++ `col), mkIdentFrom G (D ++ `rel),
    mkIdentFrom G (D ++ `eq))
  let c := Syntax.mkNumLit (toString c)
  elabCommand (← `(theorem $(id `lam_ok) : ($S).lamOk $G = true := by decide +kernel))
  elabCommand (← `(theorem $(id `ders) : GroupData.rangeAll (fun i =>
    ($S).derOk $G $D (nat_lit $c) ($d i) ($e i)) (nat_lit $a) (nat_lit $k) = true := by
      decide +kernel))

end QED.FourLoop.LoopB.NumberB.Text.Solved
