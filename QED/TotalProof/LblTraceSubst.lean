/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblTraceData
public import QED.TotalProof.LblStartPoly

/-!
# Substitution of the Feynman parameters, evaluated by the kernel

`comp` replaces the scalar products of the loop lines by their values in `x`, `y`, by Horner's rule.
The packed variables of the result are `t₁ = i (k₁)₀`, `t₃ = i (k₃)₀`, `k₁²`, `k₃²`, `k₁ · k₃`, `m`,
`x`, `y`. The function `lift` writes the variables `m t₁`, `m t₃`, `m²` of `startPoly` in this form.
-/

@[expose] public section

namespace QED.TotalProof.Lbl.Tr

open QED.ChainProof.SetDModel

/-- Split a polynomial as `X k * h + l`. -/
def split (k : ℕ) : DomPoly → Option (DomPoly × DomPoly)
  | [] => some ([], [])
  | s :: p => match split k p with
    | none => none
    | some (h, l) => bif Nat.beq (domDigit k s.1) 0 then some (h, s :: l) else
      let t := Nat.sub s.1 (domVar k)
      bif domSmall t && Nat.beq (Nat.add t (domVar k)) s.1 then some ((t, s.2) :: h, l) else none

/-- Replace variables by polynomials, with fuel. The first list is in decreasing order. -/
def comp : ℕ → List (ℕ × DomPoly) → DomPoly → Option DomPoly
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | _ + 1, [], s :: p => bif Nat.beq s.1 0 && p.isEmpty then some [s] else none
  | n + 1, (k, v) :: vs, s :: p => match split k (s :: p) with
    | none => none
    | some (h, l) => match comp n ((k, v) :: vs) h, comp n vs l with
      | some a, some b => match domMulO v a with
        | none => none
        | some r => some (domAdd r b)
      | _, _ => none

/-- The scalar products of `dots` in terms of `x`, `y`. -/
def dotVals : List (ℕ × DomPoly) :=
  [(8, [(32768, 1), (1074790400, -2), (2147484672, 1), (34359771136, -2), (35434528768, 2),
    (68719509504, 1)]), (7, [(1048576, 1), (1073742848, -1), (1074790400, -1), (2147484672, 1),
    (34359771136, -1), (34360786944, -1), (35434528768, 2), (68719509504, 1)]), (6, [(1024, 1),
    (1073742848, -2), (2147484672, 1), (34360786944, -2), (35434528768, 2), (68719509504, 1)]),
    (5, [(1074790400, -1), (2147484672, 1), (34359771136, -1), (35434528768, 2),
    (68719509504, 1)]), (4, [(1073742848, -1), (2147484672, 1), (34360786944, -1),
    (35434528768, 2), (68719509504, 1)]), (3, [(2147484672, 1), (35434528768, 2),
    (68719509504, 1)]), (2, [(32, 1), (1073741825, -1), (34359738400, -1)]), (1, [(1, 1),
    (1073741825, -1), (34359738400, -1)]), (0, [(1073741825, -1), (34359738400, -1)])]

/-- Twice the signed Feynman weights of the six slots. -/
def slotWeight : Fin 6 → DomPoly :=
  ![[(34359738368, 2), (35433480192, -2), (68719476736, -2)], [(1073741824, 2), (2147483648, -2),
    (35433480192, -2)], [(0, 1), (1073741824, -2), (2147483648, 1), (34359738368, -2),
    (35433480192, 2), (68719476736, 1)], [(2147483648, -1)], [(35433480192, -2)],
    [(68719476736, -1)]]

/-- The contribution of one slot, with the factor `d`. -/
def slotTerm (d : ℤ) (w : DomPoly) (F : DomPoly × DomPoly) : Option DomPoly :=
  match comp 20 dotVals F.1, comp 20 dotVals F.2 with
  | some a, some b => bif domValid a && domValid b then
      domMulO (domShift (0, d) w) (domAdd (domShift (33554432, 1) a) (domShift (67108864, 1) b))
    else none
  | _, _ => none

/-- Write `m t₁`, `m t₃`, `m²` in the variables `t₁`, `t₃`, `m`, with the factor four. -/
def lift : DomPoly → Option DomPoly
  | [] => some []
  | s :: p =>
    let q := Nat.add (domDigit 0 s.1) (Nat.add (domDigit 1 s.1) (domDigit 5 s.1))
    bif domSmall s.1 && Nat.ble q 15 then
      match lift p with
      | none => none
      | some r => some ((Nat.add s.1 (Nat.mul 33554432 q), Int.mul 4 s.2) :: r)
    else none

/-- The comparison in one degree. -/
def finalCheck (d : ℤ) (F : Fin 6 → DomPoly × DomPoly) (P : DomPoly) : Bool :=
  match slotTerm d (slotWeight 0) (F 0), slotTerm d (slotWeight 1) (F 1),
    slotTerm d (slotWeight 2) (F 2), slotTerm d (slotWeight 3) (F 3),
    slotTerm d (slotWeight 4) (F 4), slotTerm d (slotWeight 5) (F 5), lift P with
  | some a, some b, some c, some e, some f, some g, some r =>
    (domSum 40 [a, b, c, e, f, g, domSum 40 (r.map fun s => [s])]).isEmpty
  | _, _, _, _, _, _, _ => false

theorem finalCheck_zero : finalCheck 8 (fun i => slotPoly i 0) startPoly₀ = true := by
  decide +kernel

theorem finalCheck_one : finalCheck 2 (fun i => slotPoly i 1) startPoly₁ = true := by
  decide +kernel

theorem finalCheck_two : finalCheck 1 (fun i => slotPoly i 2) startPoly₂ = true := by
  decide +kernel

end QED.TotalProof.Lbl.Tr

end
