/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabels
public import QED.FourLoop.LineTrace.PackedText

/-! # The tests of a run that need no Mathlib

* `Table`, `Part`, `Tested`: the registers of a run and its parts;
* `labParts`: the run on claims, through the parts;
* `okLab`: the test of the notes of all parts; `okGram`: the test of the scalar products.

The proofs are in `PackedRuns`, `PackedLabelParts` and `PackedLabelWords`. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk)

/-! ### Tables and parts -/

/-- The table of the registers: claims and blocks. -/
abbrev Table := List (Nat × Nat × Blk)
/-- The register `r`. -/
def Table.reg (T : Table) (r : Nat) : Nat × Nat × Blk := T.getD r (0, 0, .nil)

/-- A part: the size of its patterns, the program, the first registers, and the registers at the end
with their places. -/
structure Part where
  N : Nat
  prog : PackedTest.LP
  start : List Nat
  first : Nat × Nat
  ends : List (Nat × Nat)

/-- The first registers of a part. -/
def envOf (T : Table) : List Nat → PackedTest.Env
  | [] => .nil
  | r :: l => .cons (T.reg r).1 (T.reg r).2.1 (T.reg r).2.2 (envOf T l)
/-- The registers at the end of a part. -/
def endOf (T : Table) (x : Nat × Nat) : List (Nat × Nat) → PackedTest.End
  | [] => .last x.1 (T.reg x.2).1 (T.reg x.2).2.1 (T.reg x.2).2.2
  | y :: l => .cons x.1 (T.reg x.2).1 (T.reg x.2).2.1 (T.reg x.2).2.2 (endOf T y l)
/-- The kernel accepts all parts. -/
def Tested (T : Table) : List Part → Prop
  | [] => True
  | p :: l => PackedTest.testP p.N p.prog (envOf T p.start) (endOf T p.first
        p.ends) = true ∧ Tested T l

open PackedTest (Mv LP)
open PackedTest.Lab

/-! ### The run on claims -/

/-- What is left of the first claim when the second is taken from it. -/
def split : Cl → Cl → Option Cl
  | .start F (.opn Q), .start F' (.opn Q') =>
    if F' = F ∧ ∀ q ∈ Q', q ∈ Q then some (.start F (.opn (Q.filter (· ∉ Q')))) else none
  | .fld p ((v, w) :: F) J t, .fld p' F' (some J') t' =>
    if p' = p ∧ F' = (v, w) :: F ∧ t' = t ∧ ∀ d ∈ J', d ∈ digsOf J w then
      some (.fld p ((v, w) :: F) (some ((digsOf J w).filter (· ∉ J'))) t) else none
  | .fld p F J (.opn Q), .fld p' F' J' (.opn Q') =>
    if p' = p ∧ F' = F ∧ J' = J ∧ ∀ q ∈ Q', q ∈ Q then some (.fld p F J (.opn (Q.filter (· ∉ Q'))))
        else none
  | _, _ => none
/-- What is left of a claim, also if all is taken. -/
def left (c c' : Cl) : Option Cl := if c' = c then some .dead else split c c'
/-- Registers with claims. -/
abbrev Book := List (Nat × Cl)
/-- The claim `c` of the register `r` is taken out of the book. -/
def take (r : Nat) (c : Cl) : Book → Option Book
  | [] => none
  | x :: B => match (if x.1 = r then left x.2 c else none) with
    | some c' => some ((x.1, c') :: B)
    | none => (take r c B).map (x :: ·)
/-- The claims `R` of the registers `l` are taken out of the book. -/
def takes : List Nat → List Cl → Book → Option Book
  | [], [], B => some B
  | r :: l, c :: R, B => (take r c B).bind (takes l R)
  | _, _, _ => none
/-- The claims of the registers at the end; nothing else may be left. -/
def gather : List (Nat × Nat) → List Cl → Option Book
  | [], R => if R.all spent = true then some [] else none
  | x :: l, R => match R[x.1]? with
    | none => none
    | some c => (gather l (R.set x.1 .dead)).map ((x.2, c) :: ·)
/-- A part with its notes: the claims of its first registers and the tags. -/
structure LabPart where
  part : Part
  cl : List Cl
  tags : List Tag
/-- One part. -/
def labPart (P : Par) (p : LabPart) (B : Book) : Option Book :=
  if p.part.N ≤ 2 ^ PackedTest.K then (takes p.part.start p.cl B).bind fun B' =>
      (runClaims P p.part.prog p.tags p.cl).bind fun R =>
    (gather (p.part.first :: p.part.ends) R).map (· ++ B') else none
/-- **The run on claims, through the parts.** -/
def labParts (P : Par) : List LabPart → Book → Option Book
  | [], B => some B
  | p :: l, B => (labPart P p B).bind (labParts P l)

/-! ### The tests of a word -/

/-- For each number, the sum of its coefficients is zero. -/
def zeroL (L : List (Nat × Int)) : Bool := L.all fun x =>
    ((L.filter fun y => y.1 = x.1).map Prod.snd).sum = 0
/-- A table of the scalar products of the five generators. -/
def tab (M : List (List (List (Nat × Int)))) (i j : Nat) : List (Nat × Int) :=
    (M.getD i []).getD j []
/-- The table is symmetric, and the external momentum has the square 1. -/
def okGram (M : List (List (List (Nat × Int)))) : Bool :=
  decide (M.length ≤ 5) && M.all (fun r => r.length ≤ 5) && (List.range 5).all (fun i =>
      (List.range 5).all fun j => tab M i j = tab M j i) &&
    decide (tab M 0 0 = [(0, 1)])
/-- The five components. -/
abbrev five : List Nat := [0, 1, 2, 3, 4]
/-- The register has no records. -/
def isNil : Blk → Bool
  | .nil => true
  | _ => false
/-- An entry of the book without value. -/
def gone (T : Table) (x : Nat × Cl) : Bool :=
    spent x.2 || (decide (x.2 = .waste) && isNil (T.reg x.1).2.2)
/-- At the end only the claim `fin` of the register `e` is left. -/
def okEnd (T : Table) (e : Nat) : Book → Bool
  | [] => false
  | x :: B => if x = (e, .fin) then B.all (gone T) else gone T x && okEnd T e B
/-- **The test of the notes**: from the registers `i`, without open indices, and `j`, with the open
index 1, to the register `e` with the labels. -/
def okLab (P : Par) (T : Table) (FY FX : List (Nat × Nat)) (qs : List LabPart) (i j e : Nat) :
    Bool :=
  okBad FY .one && okBad FX (.opn five) && match labParts P qs [(i, .start FY .one),
      (j, .start FX (.opn five))] with
    | none => false
    | some B => okEnd T e B
end QED.FourLoop.LineTrace.PackedSound
