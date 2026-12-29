/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLayouts

/-! # The change from scalar products to labels: the rules

The scalar products are linear in the labels. After the run of a word the exponents of the fourteen
scalar products stand in the key; steps with `mon` and changes of the layout replace them, one after
the other, by exponents of the labels.

Each register has a claim (`Cl`): how its keys are read as numbers. A step takes parts of the claims
of its registers and gives them to the new register (`Use`). `runClaims` follows a program and
refuses it if a term is not the expected one. It looks neither at the hints nor at the registers. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedTest
deriving instance DecidableEq for Mv

/-- the bits `bad` of the full key are zero in all records -/
noncomputable def clean (N bad : Nat) (t : Blk) : Bool := Blk.rec (motive := fun _ => Bool) true
    (fun c n x _ ih =>
  cif (Nat.ble n N) (cif (Nat.beq (Nat.land (Nat.shiftRight bad E) c) (nat_lit 0))
    (cif (Nat.beq (Nat.land x (Nat.mul (Nat.land (low (len n)) (U N)) (Nat.shiftLeft bad V)))
        (nat_lit 0)) ih false) false) false) t

namespace Lab

/-- A term with `mon`: factor, mask, value, what goes from the head, what comes to the key,
register. -/
structure MT where
  c : Int
  mask : Nat
  val : Nat
  dn : Nat
  up : Nat
  j : Nat
deriving DecidableEq
/-- The terms of a sum, if all are `mon` with small factors. -/
def terms : Sum → Option (List MT)
  | .nil => some []
  | .cons p r (.mon mask val dn up) j tl =>
    if p < 2 ^ 31 ∧ r < 2 ^ 31 then (terms tl).map (⟨(p : Int) - r, mask, val, dn, up, j⟩ :: ·)
        else none
  | .cons _ _ _ _ _ => none

/-- What follows the scalar products in a key. `one`: nothing, the factor is 1; `vec q`: nothing,
the factor is the component `q` of the transfer; `opn Q`: the digit of the open index, contracted
with the components `Q` of the transfer. -/
inductive Tail | one | vec (q : Nat) | opn (Q : List Nat)
deriving DecidableEq
/-- How a register is read.
* `dead`: it is used up;
* `waste`: only a register without records may have it;
* `start F t`: exponents of the scalar products; those of `F` with their widths can occur;
* `fld p F J t`: exponents of the labels; from the bit `p` of the code on the exponents of the
  scalar products `F`; only the records whose first exponent is in `J` count, all if there is no
  `J`;
* `cnt t`: exponents of the labels, and their sum in the code;
* `lab t`: exponents of the labels; from here on for the labels themselves and not for their halves;
* `five t`: the same in fields of five bits;
* `fin`: the same, with the inverse labels of the lines. -/
inductive Cl | dead | waste | start (F : List (Nat × Nat)) (t : Tail)
  | fld (p : Nat) (F : List (Nat × Nat)) (J : Option (List Nat)) (t : Tail) 
  | cnt (t : Tail) | lab (t : Tail) | five (t : Tail) | fin
deriving DecidableEq
/-- What a step takes from a register.
* `all`: everything, the claim moves to the new register;
* `mul e`: the records with the first exponent `e`, times the scalar product as a sum of labels;
* `cop d`: the records with the first exponent `d`;
* `con q`: the contraction with the component `q` of the transfer;
* `zer`: the contraction with the component `0`, in the scalar products;
* `wei`: the records with the sum `d` of the exponents, times `2 ^ (6 - d)`;
* `fin`: the records times the inverse labels of the transfer. -/
inductive Use | all | mul (e : Nat) | cop (d : Nat) | con (q : Nat) | zer | wei | fin
/-- The scalar products of the generators as sums of labels, the components of the transfer as sums
of inverse labels, the labels that can be inverted. The label `z` is the variable `z + 1`, the
constant is the variable `0`. -/
structure Par where
  G : Nat → Nat → List (Nat × Int)
  W : Nat → List (Nat × Int)
  ls : List Nat

/-- The generators of the scalar product with the number `p`. -/
def gp : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3),
      (3, 4), (4, 4)]
def Par.poly (P : Par) (v : Nat) : List (Nat × Int) := P.G (gp.getD v (0, 0)).1 (gp.getD v (0, 0)).2
/-- The key of a variable. -/
def un : Nat → Nat
  | 0 => 0
  | z + 1 => 8 ^ z
/-- The place of a label in the last layout. -/
def pos (i : Nat) : Nat := if i < 8 then 5 * i else 3 + 5 * i
def upL (l : List Nat) : Nat := l.foldr (fun i s => 2 ^ pos i + s) 0
/-- The variables are the constant and the fourteen labels. -/
def small (l : List (Nat × Int)) : Bool := l.all fun x => x.1 ≤ 14
/-- The claim of a register whose records have the first exponent `d`. -/
def newF (p v w : Nat) (F : List (Nat × Nat)) (t : Tail) (d : Nat) : Cl :=
  if d = 0 then .fld (p + w) F none t else .fld p ((v, w) :: F) (some [d]) t
/-- The digits that count. -/
def digsOf (J : Option (List Nat)) (w : Nat) : List Nat := match J with
  | none => List.range (2 ^ w)
  | some J => J
def less (J : List Nat) (d : Nat) : List Nat := J.filter fun x => x ≠ d
/-- The terms of a use, and what is left of the claim. -/
def use (P : Par) (new : Cl) (j : Nat) : Use → Cl → Option (List MT × Cl)
  | .all, c => if new = c then some ([⟨1, 0, 0, 0, 0, j⟩], .dead) else none
  | .mul e, .fld p ((v, w) :: F) J t =>
    if new = newF p v w F t (e - 1) ∧ 1 ≤ e ∧ e < 2 ^ w ∧ e ∈ digsOf J w ∧ small (P.poly v) then
      some ((P.poly v).map fun x => ⟨x.2, (2 ^ w - 1) * 2 ^ p, e * 2 ^ p, 2 ^ p, un x.1, j⟩,
        .fld p ((v, w) :: F) (some (less (digsOf J w) e)) t) else none
  | .cop d, .fld p ((v, w) :: F) J t =>
    if new = newF p v w F t d ∧ d < 2 ^ w ∧ d ∈ digsOf J w then
      some ([⟨1, (2 ^ w - 1) * 2 ^ p, d * 2 ^ p, 0, 0, j⟩], .fld p ((v, w) :: F)
          (some (less (digsOf J w) d)) t) else none
  | .con q, .fld p [] J (.opn Q) =>
    if new = .fld 0 [] none (.vec q) ∧ q < 5 ∧ q ∈ Q ∧ (List.range 5).all (fun k => small (P.G q k))
        then
      some ((List.range 5).flatMap fun k => (P.G q k).map fun x => ⟨x.2, 7 * 2 ^ p, (k + 1) * 2 ^ p,
          (k + 1) * 2 ^ p, un x.1, j⟩,
        .fld p [] J (.opn (less Q q))) else none
  | .zer, .start F (.opn Q) =>
    if new = .waste ∧ 0 ∈ Q then
      some ((List.range 5).map fun k => ⟨1, 15 * 2 ^ 15, (k + 1) * 2 ^ 15, (k + 1) * 2 ^ 15, un k,
          j⟩,
        .start F (.opn (less Q 0))) else none
  | .wei, .cnt t => if new = .lab t then
      some ((List.range 7).map fun d => ⟨(2 ^ (6 - d) : Nat), 127, d, d, 0, j⟩, .dead) else none
  | .fin, .five .one => if new = .fin ∧ P.ls.Nodup ∧ P.ls.all (· < 14) then
      some ([⟨1, 0, 0, 0, upL P.ls, j⟩], .dead) else none
  | .fin, .five (.vec q) => if new = .fin ∧ P.ls.Nodup ∧ P.ls.all (· < 14) ∧ (P.W q).all (fun x =>
        x.1 ∈ P.ls) then
      some ((P.W q).map fun x => ⟨4 * x.2, 0, 0, 0, upL (less P.ls x.1), j⟩, .dead) else none
  | _, _ => none
/-- The terms of a step from its uses, and what is left of the claims. -/
def uses (P : Par) (new : Cl) : List (Use × Nat) → List Cl → Option (List MT × List Cl)
  | [], R => some ([], R)
  | (a, j) :: us, R => match R[j]? with
    | none => none
    | some c => match use P new j a c with
      | none => none
      | some (ts, c') => match uses P new us (R.set j c') with
        | none => none
        | some (ts', R') => some (ts ++ ts', R')

/-- The change of the layout that brings the exponents of `F` one after the other into the code,
from the bit `p` on. -/
def mvF : List (Nat × Nat) → Nat → Tail → Mv
  | [], p, .opn _ => if p < 15 then .dn (7 * 2 ^ 58) (15 - p) .nil else .up (7 *
        2 ^ 58) (p - 15) .nil
  | [], _, _ => .nil
  | (v, w) :: F, p, t => .up ((2 ^ w - 1) * 2 ^ (3 * v)) (43 + p - 3 * v) (mvF F (p + w) t)
/-- The fourteen exponents of the labels move by `f`. -/
def mvL (f : Nat → Nat) (l : Mv) : Mv := (List.range 14).foldr (fun i l => .up (7 * 2 ^ (3 * i))
    (f i) l) l
/-- The exponents of the labels stay, and their sum comes into the code. -/
def mvC : Mv := mvL (fun _ => 0) (mvL (fun i => 43 - 3 * i) .nil)
/-- The last change of the layout. -/
def mv5 : Mv := mvL (fun i => pos i - 3 * i) .nil
def okF (F : List (Nat × Nat)) : Bool := decide (F.map Prod.fst).Nodup && F.all fun x => x.1 <
    14 && x.2 ≤ 3
/-- The first change of the layout leaves the component `0` to the test in the scalar products. -/
def main : Tail → Tail
  | .opn Q => .opn (less Q 0)
  | t => t
def side : Tail → Tail
  | .opn Q => .opn (Q.filter fun q => q = 0)
  | _ => .opn []
def closedTail : Tail → Bool
  | .opn _ => false
  | _ => true
/-- Nothing is left of the claim. -/
def spent : Cl → Bool
  | .dead => true
  | .start _ (.opn []) => true
  | .fld _ [] _ (.opn []) => true
  | .fld _ (_ :: _) (some []) _ => true
  | _ => false

/-- The notes to a program: for a step the claim of the new register and the uses; for a change of
the layout the kind. -/
inductive Tag | st (new : Cl) (us : List (Use × Nat)) | lay | layC | lay5
/-- **The run on claims.** -/
def runClaims (P : Par) : LP → List Tag → List Cl → Option (List Cl)
  | .nil, [], R => some R
  | .st _ _ _ _ s _ tl, .st new us :: l, R => match uses P new us R with
    | none => none
    | some (ts, R') => if terms s = some ts then runClaims P tl l (new :: R') else none
  | .rel i m tl, .lay :: l, R => match R[i]? with
    | some (.start F t) => if okF F ∧ m = mvF F 0 t then runClaims P tl l (.fld 0 F none (main t) ::
          R.set i (.start F (side t))) else none
    | _ => none
  | .rel i m tl, .layC :: l, R => match R[i]? with
    | some (.fld _ [] _ t) => if closedTail t ∧ m = mvC then runClaims P tl l (.cnt t :: R.set i
          .dead) else none
    | _ => none
  | .rel i m tl, .lay5 :: l, R => match R[i]? with
    | some (.lab t) => if closedTail t ∧ m = mv5 then runClaims P tl l (.five t :: R.set i
          .dead) else none
    | _ => none
  | _, _, _ => none

/-- The width of a scalar product. -/
def wd (F : List (Nat × Nat)) (v : Nat) : Nat := match F.lookup v with | some w => w | none => 0
/-- The bits that must be zero in a register with the claim `start F t`. -/
def bad (F : List (Nat × Nat)) (t : Tail) : Nat :=
  2 ^ 79 - 1 - F.foldr (fun x s => (2 ^ x.2 - 1) * 8 ^ x.1 + s) 0 -
    match t with | .opn _ => 7 * 2 ^ 58 | _ => 0
/-- The bits are the right ones. -/
def okBad (F : List (Nat × Nat)) (t : Tail) : Bool :=
  (List.range 14).all (fun v => bad F t / 8 ^ v % 8 = 8 - 2 ^ wd F v ∧ wd F v ≤ 3) &&
    decide (bad F t / 2 ^ 43 = 2 ^ 36 - 1 - match t with | .opn _ => 7 * 2 ^ 15 | _ => 0)
end Lab
end QED.FourLoop.LineTrace.PackedTest
