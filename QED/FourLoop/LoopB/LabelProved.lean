/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelBounded
public import QED.FourLoop.LoopB.LabelSystemNums
public import QED.FourLoop.LoopB.LabelSeedText
public meta import QED.FourLoop.LoopB.LabelSeedText

/-!
# Many certificates in one text

`system_proved V u "c₁ ;; c₂ ;; …"` reads the certificates `c₁`, `c₂`, … for the tables `V`. For
the certificate with the name `n` it runs the two commands

* `system_rows_diff V "c"`, which defines `V.n`;
* `theorem n_ok : V.n.Ok N label V u := …`, where the kernel computes all tests.

A certificate is the text of `system_rows_diff`, which begins with the name `n`. Two other forms
have words in front of the name: `short` stands for `system_rows_short_diff`, and `orders n k` for
`system_rows_orders_diff V n k`.

`system_vanishes V "n₁ n₂-m₂ …"` proves for each name `n` of the list that the relation holds:

* `theorem n_vanishes {bad} : (V.n.full K N V).Vanishes bad value := …`, or with `V.n.form K N V`
  for a certificate with several orders.

The word `r5-9` stands for the names `r5`, …, `r9`. The proof uses `V_ready`, which is a proof of
`SysTab.Ready` or of `SysTab.Bounded`.

The names `N`, `K`, `label`, `labels_ok`, `value` and `V_ready` are those of the namespace in which
the commands stand. Both commands only write other commands. So every theorem has its own name and
its own statement, and the kernel checks it as if it stood in the file.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text

open Lean Elab Command

/-- The words between the words `;;`. -/
def certsOf (ws : List String) : List (List String) :=
  (ws.foldr (fun w l => if w == ";;" then [] :: l else
    match l with
    | [] => [[w]]
    | u :: l => (w :: u) :: l) [[]]).filter (!·.isEmpty)

/-- The names of a list with ranges: `r5-9` stands for `r5`, …, `r9`. -/
def namesOf (ws : List String) : Except String (List String) :=
  return (← ws.mapM fun w => do
    match w.splitOn "-" with
    | [n] => return [n]
    | [n, b] =>
      let p := (n.takeWhile Char.isAlpha).toString
      let (some a, some b) := ((n.drop p.length).toNat?, b.toNat?) | throw s!"wrong range {w}"
      if b < a then throw s!"empty range {w}"
      return (List.range (b + 1 - a)).map fun i => s!"{p}{a + i}"
    | _ => throw s!"wrong word {w}").flatten

/-- Runs `x` and leaves out its messages which are only information. -/
def quietly (x : CommandElabM Unit) : CommandElabM Unit := do
  let old := (← get).messages
  modify fun s => { s with messages := {} }
  try x finally
    modify fun s => { s with messages :=
      s.messages.toList.foldl (fun l m => if m.severity == .information then l else l.add m) old }

/-- See the head of the file. -/
elab "system_proved " v:ident ppSpace u:term:max ppSpace s:str : command => do
  let cs := certsOf (words s.getString)
  let N := mkIdent `N
  let label := mkIdent `label
  let labelsOk := mkIdentFrom v `labels_ok
  discard <| liftCoreM <| realizeGlobalConstNoOverload labelsOk
  for c in cs do
    let (kind, ws) : List String × List String := match c with
      | "short" :: ws => (["short"], ws)
      | "orders" :: n :: k :: ws => (["orders", n, k], ws)
      | ws => ([], ws)
    let n :: _ := ws | throwErrorAt s "a certificate has no name"
    let t := Syntax.mkStrLit (" ".intercalate ws)
    let q := mkIdentFrom s (v.getId ++ .mkSimple n)
    let ok := mkIdentFrom s (.mkSimple s!"{n}_ok")
    match kind with
    | ["orders", a, b] =>
      let (some a, some b) := (a.toNat?, b.toNat?) | throwErrorAt s "wrong orders of {n}"
      quietly <| elabCommand (← `(system_rows_orders_diff $v $(quote a) $(quote b) $t))
      elabCommand (← `(theorem $ok : ($q).Ok $N $label $v $u :=
        ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩))
    | _ =>
      if kind.isEmpty then quietly <| elabCommand (← `(system_rows_diff $v $t))
      else quietly <| elabCommand (← `(system_rows_short_diff $v $t))
      elabCommand (← `(theorem $ok : ($q).Ok $N $label $v $u :=
        SysCert.ok_of_short $labelsOk (by decide +kernel)
          ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩))
  logInfo m!"{cs.length} certificates"

/-- See the head of the file. -/
elab "system_vanishes " v:ident ppSpace s:str : command => do
  let ns ← match namesOf (words s.getString) with
    | .ok ns => pure ns
    | .error e => throwErrorAt s e
  let K := mkIdent `K
  let N := mkIdent `N
  let value := mkIdent `value
  let bad := mkIdent `bad
  let ready := mkIdentFrom v (v.getId.appendAfter "_ready")
  let some r := (← getEnv).find? (← liftCoreM <| realizeGlobalConstNoOverload ready)
    | throwErrorAt v "the tables are not ready"
  let wide := r.type.getForallBody.isAppOf ``SysTab.Bounded
  for n in ns do
    let q := mkIdentFrom s (v.getId ++ .mkSimple n)
    let ok := mkIdentFrom s (.mkSimple s!"{n}_ok")
    let nm := mkIdentFrom s (.mkSimple s!"{n}_vanishes")
    let some c := (← getEnv).find? (← liftCoreM <| realizeGlobalConstNoOverload q)
      | throwErrorAt s "there is no certificate {n}"
    let stmt ← if c.type.isConstOf ``OrdCert then `((($q).form $K $N $v).Vanishes $bad $value)
      else `((($q).full $K $N $v).Vanishes $bad $value)
    let pf ← match c.type.isConstOf ``OrdCert, wide with
      | true, true => `(OrdCert.Ok.vanishes_of_bounded $ok $ready)
      | true, false => `(OrdCert.Ok.vanishes $ok $ready)
      | false, true => `(SysCert.Ok.vanishes_of_bounded $ok $ready (by decide +kernel))
      | false, false => `(SysCert.Ok.vanishes $ok $ready (by decide +kernel))
    elabCommand (← `(theorem $nm {$bad : Finset ℝ} : $stmt := $pf))
  logInfo m!"{ns.length} relations"

end QED.FourLoop.LoopB.NumberB.Text
