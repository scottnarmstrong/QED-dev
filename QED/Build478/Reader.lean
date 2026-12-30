/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import Lean.Elab.Command

/-!
# Local binary reader for checked Form C declarations

The stream contains only natural literals, references, applications, ordered lists and
declarations. Names of new declarations are local to Trace. No proof is interpreted by
the reader. The kernel checks every declaration, including every use of reflexivity.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.Reader

open Lean Elab Command

private def word (data : ByteArray) (p : Nat) :=
  data[p]!.toNat + 256 * (data[p+1]!.toNat +
    256 * (data[p+2]!.toNat + 256 * data[p+3]!.toNat))

private partial def natural (d : ByteArray) (p n : Nat) : Nat :=
  if n ≤ 8 then (d.extract p (p+8)).toUInt64LE!.toNat
  else
    let k := (n / 16) * 8
    natural d p k + (natural d (p+k) (n-k) <<< (8*k))

private def getName (d : ByteArray) (p : Nat) : CoreM Name := do
  let some str := String.fromUTF8? (d.extract (p+4) (p+4+word d p)) |
    throwError "invalid name at byte {p}"
  return str.toName

private def position (tab : Expr) (k : Nat) : CoreM Expr := do
  let some (.defnInfo defn) := (← getEnv).find? tab.constName! |
    throwError "export list unavailable"
  let mut xs := defn.value
  let mut i := 0
  while xs.isAppOfArity ``List.cons 3 do
    let v := xs.getArg! 1
    if (v.getArg! 2).rawNatLit? == some k then return mkRawNatLit i
    i := i+1
    xs := xs.getArg! 2
  throwError "no export for {k}"

private def readChunk (d : ByteArray) (a b : Nat) : CoreM Unit := do
  let root := `QED.FourLoop.GroupV.Path.FormC.Trace
  unless (← getCurrNamespace) == root do throwError "expected Trace namespace"
  let mut p := a
  let mut table : Array Expr := #[]
  while p < b do
    let tag := d[p]!.toNat
    p := p + 1
    let n := word d p
    let atRef (i : Nat) : Expr :=
      if i < 2147483648 then mkRawNatLit i else table[i - 2147483648]!
    p := p + 4
    if tag == 0 then
      table := table.push (mkRawNatLit (natural d p n))
      p := p + n
    else if tag ≤ 3 then
      let name ← getName d (p-4)
      p := p+n
      table := table.push (mkConst name (List.replicate (tag-1) .zero))
    else if tag == 4 then
      let mut e := atRef (word d p)
      p := p+4
      for _ in [:n] do
        e := mkApp e (atRef (word d p))
        p := p+4
      table := table.push e
    else if tag == 5 then
      let t := atRef (word d p)
      p := p+4
      let mut e := mkApp (mkConst ``List.nil [.zero]) t
      for _ in [:n] do
        e := mkApp3 (mkConst ``List.cons [.zero]) t (atRef (word d p)) e
        p := p+4
      table := table.push e
    else if tag == 6 then
      let some k := (atRef (word d p)).rawNatLit? | throwError "expected a key"
      table := table.push (← position (atRef n) k)
      p := p+4
    else if tag == 7 || tag == 8 then
      let name := root ++ (← getName d (p-4))
      p := p+n
      let type := atRef (word d p)
      let value := atRef (word d (p+4))
      p := p+8
      if tag == 7 then
        addDecl (forceExpose := true) (.defnDecl
          { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
      else
        addDecl (.thmDecl { name, levelParams := [], type, value })
      table := table.push (mkConst name)
    else throwError "unknown tag {tag}"
  unless p == b && b ≤ d.size do throwError "incorrect frame length"

/-- Each command decodes one bounded frame from a named input. -/
elab "trace_frame " f:str a:num b:num : command => liftCoreM do
  let data ← IO.FS.readBinFile f.getString
  readChunk data a.getNat b.getNat

end QED.FourLoop.GroupV.Path.FormC.Trace.Reader

end
