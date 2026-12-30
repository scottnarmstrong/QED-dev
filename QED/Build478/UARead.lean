/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import Lean.Elab.Command

/-!
# Reading little-endian integer literals

The bytes are decoded before elaboration. The resulting expressions are ordinary
natural and integer literals in the declarations checked by the kernel.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.FormC.UpperA.Bytes

open Lean

private def octetWord (b : ByteArray) (i : Nat) : Nat :=
  (b.extract i (i + 8)).toUInt64LE!.toNat

/-- Read a four-byte unsigned integer. -/
def word (b : ByteArray) (i : Nat) : Nat :=
  if i + 8 ≤ b.size then ((b.extract i (i + 8)).toUInt64LE!).toUInt32.toNat
  else b[i]!.toNat + (b[i+1]!.toNat <<< 8) + (b[i+2]!.toNat <<< 16) + (b[i+3]!.toNat <<< 24)

private def block (b : ByteArray) (i : Nat) : Nat :=
  let lo := octetWord b i ||| (octetWord b (i + 8) <<< 64)
  let hi := octetWord b (i + 16) ||| (octetWord b (i + 24) <<< 64)
  lo ||| (hi <<< 128)

private def repeat128 : Nat := ((1 <<< 1024) - 1) / ((1 <<< 64) - 1)

private def block128 (b : ByteArray) (i : Nat) : Nat :=
  -- The two slices are equal exactly when every eight-byte word is the same.
  if (b.extract i (i + 120)).beq (b.extract (i + 8) (i + 128)) then
    octetWord b i * repeat128
  else
    let lo := block b i ||| (block b (i + 32) <<< 256)
    let hi := block b (i + 64) ||| (block b (i + 96) <<< 256)
    lo ||| (hi <<< 512)

/-- Read a balanced concatenation of bytes. -/
partial def digits (b : ByteArray) (i len : Nat) : Nat :=
  if len == 128 then block128 b i
  else if len == 32 then block b i
  else if len == 8 then octetWord b i
  else if len < 8 then Id.run do
    if len == 4 then return word b i
    if len == 0 then return 0
    if i + 8 ≤ b.size then return octetWord b i &&& ((1 <<< (8 * len)) - 1)
    let mut r := 0
    for j in [:len] do
      r := r ||| (b[i+j]!.toNat <<< (8 * j))
    return r
  else
    let m := if len > 128 then max 128 ((len / 256) * 128)
      else if len > 32 then 32 else 8
    digits b i m ||| (digits b (i + m) (len - m) <<< (8 * m))

/-- A signed literal and the index of the next record. -/
def next (b : ByteArray) (i : Nat) : Expr × Nat :=
  let k := word b i
  let n := k / 2
  let v := digits b (i + 4) n
  let e := if k % 2 = 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit v)
    else mkApp (mkConst ``Int.negSucc) (mkRawNatLit v)
  (e, i + 4 + n)

end QED.FourLoop.GroupV.Path.FormC.UpperA.Bytes

end
