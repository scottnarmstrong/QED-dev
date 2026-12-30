/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import Lean.Elab.Command

/-!
# Compact binary input for signed products

The expression format follows Form C's binary declarations, with one extra instruction for a
natural literal obtained by widening a biased digit block. All generated declarations go to
the kernel. The decoder supplies data and has no role in the soundness theorem.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.FormC.Trace.JetReader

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

private def repeatBits (x s l : Nat) : Nat := Id.run do
  let mut a := x
  for i in [:l] do
    a := a + (a <<< (s <<< i))
  return a

private def ones (i : Nat) := (1 <<< i) - 1

private def widen (p q a x : Nat) : Nat := Id.run do
  if p == q || a < 2 then return x
  let n := (a - 1).log2 + 1
  let mut v := x
  for i in [:n] do
    let k := n - i - 1
    let mask := repeatBits (ones (p <<< k)) (q <<< (k+1)) i
    let lo := v &&& mask
    v := lo + ((v - lo) <<< ((q - p) <<< k))
  return v

private def copiesOf (x s a : Nat) : Nat :=
  if a == 1 then x else repeatBits x s ((a-1).log2 + 1) &&& ones (s*a)

private def literal (d : ByteArray) (p x : Nat) : Nat := Id.run do
  let w := word d p
  let n := word d (p+4)
  let b := word d (p+8)
  let z := word d (p+12)
  let o := word d (p+16)
  let h := word d (p+20)
  let q := word d (p+24)
  let v := (x >>> (b*z*o)) &&& ones (b*z*h)
  let y := widen (w*z) (w*n) h (widen b w (z*h) v)
  let bias := copiesOf (copiesOf (1 <<< (b-1)) w z) (w*n) h
  if q > 0 then
    let m := 1 <<< (w*n*q)
    return (m + (y <<< (w*n*o)) - (bias <<< (w*n*o))) &&& (m-1)
  return if y ≥ bias then y-bias else bias-y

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
    else if tag ≤ 3 || tag == 10 then
      let name ← getName d (p-4)
      p := p+n
      let levels := if tag == 10 then [.succ .zero] else List.replicate (tag-1) .zero
      table := table.push (mkConst name levels)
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
    else if tag == 9 then
      let some x := (atRef n).rawNatLit? | throwError "expected a block of digits"
      table := table.push (mkRawNatLit (literal d p x))
      p := p+28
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

private initialize frameCache : IO.Ref (Option (String × ByteArray)) ← IO.mkRef none

private def frameFile (name : String) : IO ByteArray := do
  if let some (path, data) ← frameCache.get then
    if path == name then return data
  let data ← IO.FS.readBinFile name
  frameCache.set (some (name, data))
  return data

/-- Each command decodes one bounded frame from a named input. -/
elab "jet_frame " f:str a:num b:num : command => liftCoreM do
  let data ← frameFile f.getString
  readChunk data a.getNat b.getNat

end QED.FourLoop.GroupV.Path.FormC.Trace.JetReader

end
