/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEPCCfgLe
public import QED.ThreeLoopE.SetEF3dFacts

/-!
# The case split of f3d: definitions

The parameters are ordered through six representatives: `s₁`, the larger of the lines `0, 3`; `s₂`,
the larger of `1, 7`; and `4, 5, 6, 2`. Let `i, j` be the largest and the second of `s₁, s₂, 4` and
`k` the largest of `2, 5, 6`. According to the order, `dSharp` is written as a sum of pieces
(`dPieces`): single terms `T_X` and differences `T_X - T_XY` in which the block `Y` is decoupled.

A configuration of a piece is one natural number `c`: the three chords (`dBe`), the critical rays
(`dCr`), the two chords between which the difference gains (`dO`, `dI`) and the circuits of the
lines (`dBit`). `dCfg` is the check of one configuration, `dZone` the check that every piece in an
order has a configuration in the table which fits this order.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3d

open SetEPC

/-! ### The terms as integer data -/

/-- The blocks of f3d. -/
inductive DBlk
  | a | p | q
  deriving DecidableEq

/-- The damped lines. -/
def dDm : DForest → Fin 9 → Bool
  | .one => fun _ => false
  | .a => ![false, false, true, false, false, false, false, false, false]
  | .p | .pa => ![false, true, true, false, false, false, false, false, false]
  | .q | .qa => ![true, false, true, false, false, false, false, false, false]

/-- The lines, with zero for the denominator without a parameter. -/
def dRow (X : DForest) (i : Fin 9) : Fin 3 → ℤ := if i = 8 then ![0, 0, 0] else dLineX X i

/-- The integer data of the term of `X`. -/
def dX (X : DForest) : PLine := ⟨dRow X, dExtX X, dDm X⟩

/-- The loop momenta and the degree of a block. -/
def dBlk : DBlk → PBlk
  | .a => ⟨![false, false, true], 3⟩
  | .p => ⟨![false, true, true], 6⟩
  | .q => ⟨![true, false, true], 6⟩

/-- The blocks of a forest element. -/
def dTX : DForest → List PBlk
  | .one => []
  | .a => [dBlk .a]
  | .p => [dBlk .p]
  | .q => [dBlk .q]
  | .pa => [dBlk .a, dBlk .p]
  | .qa => [dBlk .a, dBlk .q]

/-- The forest element with one more block. -/
def dJoin : DForest → DBlk → DForest
  | .one, .a => .a
  | .one, .p => .p
  | .one, .q => .q
  | .p, _ => .pa
  | .q, _ => .qa
  | _, .p => .pa
  | _, _ => .qa

/-! ### Configurations -/

/-- The chord `r` of a configuration. -/
def dBe (c : ℕ) (r : Fin 3) : Fin 8 := Fin.ofNat 8 ((c >>> (3 * r.val)) % 8)

/-- The chords as denominators. -/
def dB (c : ℕ) (r : Fin 3) : Fin 9 := (dBe c r).castSucc

/-- The critical rays. -/
def dCr (c : ℕ) : Fin 3 → Bool := ![false, c.testBit 9, c.testBit 10]

/-- The last outer chord on a changed line. -/
def dO (c : ℕ) : Fin 3 := Fin.ofNat 3 ((c >>> 11) % 4)

/-- The first inner chord on a changed line. -/
def dI (c : ℕ) : Fin 3 := Fin.ofNat 3 ((c >>> 13) % 4)

/-- The chord `r` may lie on the circuit of the line `e`. -/
def dBit (c : ℕ) (e : Fin 8) (r : Fin 3) : Bool := c.testBit (15 + 3 * e.val + r.val)

/-- A condition for the eight lines, written for evaluation. -/
def dAll (p : Fin 8 → Bool) : Bool :=
  p 0 && (p 1 && (p 2 && (p 3 && (p 4 && (p 5 && (p 6 && p 7))))))

/-- The circuits of `c` contain those of the lines `M`. -/
def dMsk (c : ℕ) (M : Fin 9 → Fin 3 → ℤ) : Bool :=
  dAll fun e => pAll fun r => dBit c e r || decide (M e.castSucc r = 0)

/-- **The check of one configuration** of the piece `(X, Y)`. -/
def dCfg (X : DForest) : Option DBlk → ℕ → Bool
  | none, c => pCfg1 dNu dFacts 6 (dX X) (dTX X) (dB c) &&
      pEval (pBas (dRow X) (dB c)) fun B => dMsk c (pAct (dRow X) B)
  | some Y, c =>
      pCfg2 dNu dFacts 6 (dX X) (dX (dJoin X Y)) (dTX X) (dBlk Y) (dCr c) (dB c) &&
      pEval (pBas (dRow (dJoin X Y)) (dB c)) fun B => pEval9 (pAct (dRow X) B) fun M =>
        pEval9 (pAct (dRow (dJoin X Y)) B) fun M' => dMsk c M && dMsk c M' &&
          decide (dO c = pLast (pOut M M' (pInn (dBlk Y).J B))) &&
          decide (dI c = pFst (pIns M M' (pInn (dBlk Y).J B)))

/-! ### Orders -/

/-- The representative of a line. -/
def dRep (s₁ s₂ : Fin 8) : Fin 8 → Fin 8 := ![s₁, s₂, 2, s₁, 4, 5, 6, s₂]

/-- The place of the representative of a line in the order `o`. -/
def dRk (s₁ s₂ : Fin 8) (o : List (Fin 8)) (e : Fin 8) : ℕ := o.idxOf (dRep s₁ s₂ e)

/-- The chords of `c` are `i, j, k` and the difference gains between the chords `u` and `v`. -/
def dReg (i j k : Fin 8) (u v : Fin 3) (c : ℕ) : Bool :=
  decide (dBe c 0 = i) && decide (dBe c 1 = j) && decide (dBe c 2 = k) &&
    decide (dO c = u) && decide (dI c = v)

/-- The critical rays are covered: by a line outside the first chords, or by the region. -/
def dRay (rep : Fin 8 → Fin 8) (rk : Fin 8 → ℕ) (near : Bool) (i j k : Fin 8) (c : ℕ) : Bool :=
  (!c.testBit 9 || !dAll (fun g => !(decide (rep g = g) && !dBit c g 0 &&
    (dBit c g 1 || dBit c g 2) && Nat.ble (rk g) (rk (dBe c 0)))) || near && dReg i j k 1 2 c) &&
  (!c.testBit 10 || !dAll (fun g => !(decide (rep g = g) && !dBit c g 0 && !dBit c g 1 &&
    dBit c g 2 && (Nat.ble (rk g) (rk (dBe c 0)) || Nat.ble (rk g) (rk (dBe c 1))))) ||
    !near && dReg i j k 0 1 c)

/-- The configuration `c` fits the order. -/
def dUse (rep : Fin 8 → Fin 8) (rk : Fin 8 → ℕ) (near : Bool) (i j k : Fin 8) (c : ℕ) : Bool :=
  pAll (fun r => decide (rep (dBe c r) = dBe c r)) &&
  decide (dO c ≤ dI c) &&
  Nat.ble (rk (dBe c 0)) (rk (dBe c 1)) && Nat.ble (rk (dBe c 1)) (rk (dBe c 2)) &&
  dAll (fun e => pAll fun r => !dBit c e r || Nat.ble (rk (dBe c r)) (rk e)) &&
  dRay rep rk near i j k c

/-- The first three independent lines of `X` in the order `o`, encoded. -/
def dKey (X : DForest) (o : List (Fin 8)) : ℕ :=
  let L := fun e : Fin 8 => dLineX X e.castSucc
  let u := o.headD 0
  let v := (o.find? fun e => !pAll fun r => decide
    (L u r * L e (r + 1) = L u (r + 1) * L e r)).getD 0
  let w := (o.find? fun e => decide (pDet ![L u, L v, L e] ≠ 0)).getD 0
  u.val + 8 * v.val + 64 * w.val

/-! ### Pieces -/

/-- A piece: the term `X`, or its difference with a block decoupled. -/
abbrev DPiece := DForest × Option DBlk

/-- The three differences along the small block. -/
def dPatA : List DPiece := [(.one, some .a), (.p, some .a), (.q, some .a)]

/-- The six terms. -/
def dPatS : List DPiece :=
  [(.one, none), (.a, none), (.p, none), (.q, none), (.pa, none), (.qa, none)]

/-- The differences along `P` (`s = true`) or `Q`, and along `A` in the rest. -/
def dPatF (s : Bool) : List DPiece := if s then
  [(.one, some .p), (.a, some .p), (.q, some .a)] else
  [(.one, some .q), (.a, some .q), (.p, some .a)]

/-- The differences along `P` or `Q`, the rest as single terms. -/
def dPatG (s : Bool) : List DPiece := if s then
  [(.one, some .p), (.a, some .p), (.q, none), (.qa, none)] else
  [(.one, some .q), (.a, some .q), (.p, none), (.pa, none)]

/-- One difference, the rest as single terms. -/
def dPatH (s : Bool) : List DPiece := if s then
  [(.one, none), (.p, none), (.a, some .p), (.q, none), (.qa, none)] else
  [(.one, none), (.q, none), (.a, some .q), (.p, none), (.pa, none)]

/-- All decompositions. -/
def dPats : List (List DPiece) := [dPatA, dPatS, dPatF true, dPatF false, dPatG true, dPatG false,
  dPatH true, dPatH false]

/-- The number `m` of the elements of `o` in `l`. -/
def dNth (o l : List (Fin 8)) (m : ℕ) : Fin 8 := (o.filter fun e => l.elem e).getD m 0

/-- The orders of the six representatives. -/
def dOrd (s₁ s₂ : Fin 8) : List (List (Fin 8)) := List.permutations' [s₁, s₂, 4, 5, 6, 2]

section Zone

variable (tab : DForest → Option DBlk → List ℕ)

/-- Every piece of the list has a configuration that fits the order. -/
def dFit (rep : Fin 8 → Fin 8) (o : List (Fin 8)) (rk : Fin 8 → ℕ) (near : Bool) (i j k : Fin 8)
    (l : List DPiece) : Bool :=
  l.all fun p => (fun key => (tab p.1 p.2).any fun c => Nat.beq (c % 512) key &&
    dUse rep rk near i j k c) (dKey (match p.2 with | none => p.1 | some Y => dJoin p.1 Y) o)

/-- **The check of one order.** -/
def dZone (s₁ s₂ : Fin 8) (o : List (Fin 8)) : Bool :=
  let i := dNth o [s₁, s₂, 4] 0
  let j := dNth o [s₁, s₂, 4] 1
  let k := dNth o [2, 5, 6] 0
  let F := dFit tab (dRep s₁ s₂) o (dRk s₁ s₂ o)
  let s := decide (i = s₁)
  if Nat.ble (o.idxOf j) (o.idxOf k) then
    F true i j k dPatA && (decide (i = 4) && F false i j k dPatA || F false i j k (dPatF s))
  else if i = 4 then F true i j k dPatS && F false i j k dPatS
  else if Nat.ble (o.idxOf i) (o.idxOf k) then
    F true i j k (dPatG s) && F false i j k (dPatG s)
  else F true i j k (dPatH s) && F false i j k (dPatH s)

end Zone

end QED.ThreeLoopE.SetEF3d
