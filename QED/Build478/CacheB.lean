/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.Build478.ReaderB

/-!
# Literal witnesses for wide groups

Reconstruct magnitudes from packed blocks and a list of additions, multiplications
and divisions. These are proposed values only. The sector proof checks the equations
and the agreement with stored values independently of this calculation.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.FastB
open Lean Elab Command Text

private def copiesAt (x p k : Nat) : Nat := Id.run do
  let mut y := x
  for j in [:k] do
    y := y + (y <<< (p <<< j))
  return y

private def expand (p q n x : Nat) : Nat := Id.run do
  if p == q then return x
  let mut y := x
  for j in [:n] do
    let k := n - j - 1
    let m := copiesAt ((1 <<< (p <<< k)) - 1) (q <<< (k+1)) j
    let lo := y &&& m
    y := lo + ((y - lo) <<< ((q - p) <<< k))
  return y

private def power (n : Nat) : Nat := 1 <<< n

private def spreadAt (w nz b z a x : Nat) : Int :=
  let kw := (z*a-1).log2 + 1
  let ka := (a-1).log2 + 1
  let aligned := expand (w*z) (w*nz) ka (expand b w kw x)
  let biasRow := ((power (w*z) - 1) / (power w - 1)) <<< (b-1)
  let bias := biasRow * ((power (w*nz*a) - 1) / (power (w*nz) - 1))
  (aligned : Int) - (bias : Int)

private def digitsOf (ns : Name) (ref : String) : CoreM (Nat × Nat × Nat) := do
  let some (.defnInfo d) := (← getEnv).find? (ns ++ .mkSimple ref) |
    throwError "missing digit block {ref}"
  let some b := (d.value.getArg! 0).rawNatLit? | throwError "block width"
  let some z := (d.value.getArg! 1).rawNatLit? | throwError "block length"
  let some x := (d.value.getArg! 4).rawNatLit? | throwError "block number"
  return (b,z,x)

/-- Read a group of proposed magnitudes in the order given by the recovery schedule. -/
elab "fast_witness " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut w := 0
  let mut nz := 0
  let mut c := 0
  let mut values : Std.HashMap String Int := {}
  let mut factors : Std.HashMap String Nat := {}
  let mut coeff : Std.HashMap String Int := {}
  for row in records s do
    match row.splitOn " " with
    | ["P", bits, width, rows] =>
      w ← nat bits
      nz ← nat width
      c := w * nz * (← nat rows)
      values := {}
      coeff := {}
      factors := {}
    | ["F", id, number] =>
      let some v := (← big number).rawNatLit? | throwError "no power"
      factors := factors.insert id v
    | ["K", id, terms] =>
      let mut a : Int := 0
      for t in terms.splitOn ";" do
        let [r,i,j] := t.splitOn "," | throwError "term {t}"
        let some x := r.toInt? | throwError "coefficient {r}"
        a := a + x * ↑(power (w * ((← nat i) + nz * (← nat j))))
      coeff := coeff.insert id a
    | tag :: name :: rest =>
      let mut acc : Int := 0
      if tag == "A" then
        for lane in rest do
          let [i,ref,r,h,fac] := lane.splitOn "," | throwError "lane {lane}"
          let (b,z,x) ← digitsOf (ns.getPrefix ++ `Values) ref
          let a ← nat h
          let block := (x >>> (b*z*(← nat r))) % power (b*z*a)
          let v := spreadAt w nz b z a block
          let start :: ps := fac.splitOn ":" | throwError "empty cofactor"
          let mut y ← nat start
          for p in ps do
            let some f := factors[p]? | throwError "power {p}"
            y := y * f
          acc := acc + v * ↑y * ↑(power (c*(← nat i)))
      else
        let den :: terms := rest | throwError "equation {name}"
        unless tag == "X" || tag == "D" do throwError "unknown command {tag}"
        for t in terms do
          let [k,ref] := t.splitOn "," | throwError "addend {t}"
          let some v := values[ref]? | throwError "missing value {ref}"
          let some a := coeff[k]? | throwError "missing coefficient {k}"
          acc := acc + a * v
        let some m := coeff[den]? | throwError "missing divisor {den}"
        if m == 0 then throwError "zero divisor"
        acc := -acc / m
      values := values.insert name acc
      if tag != "D" then
        addDef (ns ++ .mkSimple name) (mkConst ``Nat) (mkRawNatLit acc.natAbs)
    | _ => throwError "short record"

end QED.FourLoop.GroupV.Path.FastB

end
