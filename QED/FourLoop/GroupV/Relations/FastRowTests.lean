/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveTemplates
public import QED.FourLoop.GroupV.Relations.CompactRecords

/-!
# Fast Row Tests

Defines packed tests for relation templates, closing rows, and changes of momenta.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert Finset
namespace QED.FourLoop.GroupV.Relations
/-! ### 1. The constants of the unpacking -/
/-- a 1 in the lowest place of each of 32 fields of 128 bits -/
def o128 : ℕ :=
  0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
/-- The mask after splitting blocks of `2 * h` rows into blocks of `h` rows. -/
def stM (Y h : ℕ) : ℕ :=
  ((List.range 32).map fun r => (2 ^ 128 - 1) * 2 ^ (128 * (r % h) + h * Y * (r / h))).sum

/-- Checks the row-spacing constants and masks used to unpack a chunk. -/
def StC.ok (S : StC) : Bool :=
  let Y := 192 * S.st
  decide (2 ≤ S.st) && decide (S.o = ones Y 32) &&
    decide (S.j = ((List.range 32).map fun r => r * 2 ^ (146 + Y * r)).sum) &&
    decide (S.s1 = 16 * (Y - 128)) && decide (S.m1 = stM Y 16) &&
    decide (S.s2 = 8 * (Y - 128)) && decide (S.m2 = stM Y 8) &&
    decide (S.s3 = 4 * (Y - 128)) && decide (S.m3 = stM Y 4) &&
    decide (S.s4 = 2 * (Y - 128)) && decide (S.m4 = stM Y 2) &&
    decide (S.s5 = Y - 128) && decide (S.m5 = stM Y 1)
/-- the row `r` of the packed numbers -/
def uRow (u r : ℕ) : ℕ := u / 2 ^ (128 * r) % 2 ^ 128

/-! ### 2. Relations: one test for each host and operator, all sectors -/
/-- A term of a relation, for all sectors: `img`: at the label with the shift `up - 2`, with the
coefficient `z n_a`; `own`: at the label of the row, with the
coefficient `-c + Σ z n_a`. -/
inductive RelTerm where
  | img (up a : ℕ) (z : ℤ)
  | own (c : ℕ) (l : List (ℕ × ℤ))
deriving DecidableEq, Repr, Inhabited
/-- the shift zero -/
def up0 : ℕ := 0x0202020202020202020202020202
/-- the sign of `z n_a` is minus, if the powers of the variables in `s` are positive and the other
ones negative -/
def sg0 (s a : ℕ) (z : ℤ) : Bool := decide (z < 0) == s.testBit a
/-- the lanes of a term in the sector `s` -/
def RelTerm.at (s : ℕ) : RelTerm → List Ln
  | .img up a z => [⟨sg0 s a z, 0, up, [(a, z.natAbs)]⟩]
  | .own c l => [⟨false, 0, up0, (l.filter fun w => !sg0 s w.1 w.2).map fun w => (w.1, w.2.natAbs)⟩,
    ⟨true, c, up0, (l.filter fun w => sg0 s w.1 w.2).map fun w => (w.1, w.2.natAbs)⟩]
/-- Expands the terms of each relation segment into its lanes in the given sector. -/
def gsS (C : List (List RelTerm)) (s : ℕ) : List (List Ln) :=
  C.map fun l => l.flatMap (RelTerm.at s)
/-- the entries of the linear form -/
def ent0 (cE : ℕ) (C : List (List RelTerm)) : List Ent :=
  (C.flatten.flatMap fun u => match u with
    | .img up a z => [((List.range 14).map (upAt up), a, false, z)]
    | .own c l => (List.replicate 14 0, 14, false, -(c : ℤ)) :: l.map fun w => (List.replicate 14 0,
      w.1, false, w.2)) ++ [(List.replicate 14 0, 14, true, -(cE : ℤ))]
/-- For one variable: parts of `k`, `m` and the factor if its power is positive (`kp`, `mp`, `x`)
or not (`kn`, `mn`, `y`). -/
structure Va where
  kp : ℕ
  mp : ℕ
  x : ℕ
  kn : ℕ
  mn : ℕ
  y : ℕ
deriving DecidableEq, Repr, Inhabited
/-- the numbers of one segment for all sectors -/
structure RSg where
  o : ℕ
  k : ℕ
  m : ℕ
  v : List Va
deriving DecidableEq, Repr, Inhabited
/-- the numbers of a relation for all sectors: number of lanes, coefficient of `-(d-4)` at the
label of the row, segments -/
structure RN where
  st : ℕ
  cE : ℕ
  segs : List RSg
deriving DecidableEq, Repr, Inhabited
/-- the numbers of a segment from its terms, number of the segment `g` -/
def rsgOf (g : ℕ) (l : List RelTerm) : RSg :=
  -- lanes: number of the lane, term
  let ln : List (ℕ × RelTerm) := (l.foldl (fun (p : ℕ × List (ℕ × RelTerm)) u => (p.1 +
    (match u with | .img .. => 1 | .own .. => 2), p.2 ++ [(p.1, u)])) (1, [])).2
  let n := (l.map fun u => match u with | .img .. => 1 | .own .. => 2).sum
  let lab := fun (t up c : ℕ) => (up * 2 ^ 16 + (32 * g + t - 1) * 2 ^ 133 + c) * 2 ^ (192 * t)
  { o := ((List.range (n + 1)).map fun t => 2 ^ (192 * t)).sum
    k := (ln.map fun p =>
      match p.2 with
      | .img up _ _ => lab p.1 up 0
      | .own c _ => lab p.1 up0 0 + lab (p.1 + 1) up0 (c + 2 ^ 190)).sum
    m := (ln.map fun p => match p.2 with | .img .. => 255 * 2 ^ (192 * p.1) | .own .. => 0).sum
    v := (List.range 14).map fun a =>
      let f := fun (t : ℕ) (z : ℤ) => z.natAbs * 2 ^ (192 * t - 16 - 8 * a)
      { kp := (ln.map fun p =>
          match p.2 with
          | .img _ b z => if a = b ∧ z < 0 then 2 ^ (192 * p.1 + 190) else 0
          | .own .. => 0).sum
        kn := (ln.map fun p =>
          match p.2 with
          | .img _ b z => if a = b ∧ ¬ z < 0 then 2 ^ (192 * p.1 + 190) else 0
          | .own .. => 0).sum
        mp := (ln.map fun p =>
          match p.2 with
          | .img .. => 0
          | .own _ l => (l.map fun w =>
            if w.1 = a then 255 * 2 ^ (192 * (if w.2 < 0 then p.1 + 1 else p.1))
            else 0).foldl Nat.lor 0).foldl Nat.lor 0
        mn := (ln.map fun p =>
          match p.2 with
          | .img .. => 0
          | .own _ l => (l.map fun w =>
            if w.1 = a then 255 * 2 ^ (192 * (if w.2 < 0 then p.1 else p.1 + 1))
            else 0).foldl Nat.lor 0).foldl Nat.lor 0
        x := (ln.map fun p =>
          match p.2 with
          | .img _ b z => if a = b then f p.1 z else 0
          | .own _ l => (l.map fun w =>
            if w.1 = a then f (if w.2 < 0 then p.1 + 1 else p.1) w.2 else 0).sum).sum
        y := (ln.map fun p =>
          match p.2 with
          | .img _ b z => if a = b then f p.1 z else 0
          | .own _ l => (l.map fun w =>
            if w.1 = a then f (if w.2 < 0 then p.1 else p.1 + 1) w.2 else 0).sum).sum } }
/-- the sums over the variables: `k`, `m`, `x`, `y` for the sector `s` -/
noncomputable def vaS (l : List Va) : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Sg) → Sg :=
  List.rec (fun _ k m x y f => f k m x y) (fun v _ ih s k m x y f => Va.rec
    (fun kp mp vx kn mn vy =>
    Bool.rec (ih (Nat.shiftRight s 1) (Nat.add k kn) (Nat.lor m mn) x (Nat.add y vy) f)
      (ih (Nat.shiftRight s 1) (Nat.add k kp) (Nat.lor m mp) (Nat.add x vx) y f)
      (Nat.beq (Nat.land s 1) 1)) v) l
/-- **The numbers of the template in the sector `s`**; `O` has a 1 for each row. -/
noncomputable def relS (O : ℕ) (R : RN) (s : ℕ) : List Sg :=
  RN.rec (fun _ cE segs => List.rec (Bool.rec [Sg.E (Nat.mul O (Nat.shiftLeft
    (Nat.add 0x1f84002020202020202020202020202020000 cE) 192))] [] (Nat.beq cE 0))
    (fun g _ ih => RSg.rec (fun o k m v => List.cons (vaS v s k m 0 0 fun k m x y => Sg.I o
      (Nat.mul O k) x y (Nat.mul O m)) ih) g) segs) R
/-- **The test of a relation, once for each host and operator.** -/
def relC (P : Prob) (k : ℕ) (q : Scal) (i j : ℕ) (A B : ℤ)
    (C : List (List RelTerm)) (R : RN) : Bool :=
  decide (R.segs = C.zipIdx.map fun u => rsgOf u.2 u.1) && decide (A ≠ 0) && decide (2 ≤ R.st)
    && decide (R.cE < 2 ^ 16) && decide (C.length ≤ 63) &&
  (C.all fun l => let n := (l.map fun u => match u with | .img .. => 1 | .own .. => 2).sum
    decide (n < R.st) && decide (n ≤ 32) && l.all fun u => match u with
      | .img up a z => decide (up < 2 ^ 112) && decide (a < 14) && decide (z ≠ 0) && decide
        (z.natAbs ≤ 32) && ((List.range 14).all fun b => decide (-1 ≤ upAt up b ∧ upAt up b ≤ 1) &&
          (decide (b < 11) || decide (upAt up b ≤ 0) || decide (a = b)))
      | .own c l => decide (c + 7 * (l.map fun w => w.2.natAbs).sum < 2 ^ 16) && decide
        ((l.map fun w => w.2.natAbs).sum ≤ 32) && l.all fun w => decide (w.1 < 14) && decide
        (w.2 ≠ 0)) &&
  sameL A B (ent0 R.cE C) (entT (P.relTerms k q 0 i j))
/-- `Σ_{a < 14, a ∉ s} 256^a` -/
def notS (s : ℕ) : ℕ := ((List.range 14).map fun a => if s.testBit a then 0 else 256 ^ a).sum
/-- a chunk of relations; `q1 = notS s` -/
noncomputable def relD (S : StC) (R : RN) (s q1 c n u : ℕ) (v : VR) : Dat :=
  datC S c n 0x6060606060606060606060606060000 (fun x => x) (relS S.o R s)
    (Nat.sub 0xfffffffffffffffffffffffffffffffff0000 (Nat.mul q1 0xff0000)) (Nat.mul q1 0xff0000)
    u v
/-- **The test of the powers of a chunk of relations**: all digits at most 7, those outside of the
sector at most 5, family `f`, zero from the row `n` on. -/
noncomputable def relU (q1 f n u : ℕ) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (Nat.beq (Nat.land (Nat.add u
    (Nat.mul o128 (Nat.mul 2 q1))) (Nat.mul o128 (Nat.mul 8 q1))) 0)
    (Nat.beq (Nat.land u (Nat.mul o128 0xfffff8f8f8f8f8f8f8f8f8f8f8f8f8f8))
      (Nat.mul (Nat.mod o128 (Nat.pow 2 (Nat.mul 128 n))) (Nat.shiftLeft f 112)))) (Nat.ble n 32))
      (Nat.ble f 31)

/-! ### 3. Closing rows -/
/-- the labels of a chunk of closing rows -/
def labsU (n u : ℕ) : List ℕ := (List.range n).map (uRow u)
/-- a chunk of closing rows; `S` are the constants for two lanes -/
noncomputable def closeD (S : StC) (c n u : ℕ) (v : VR) : Dat :=
  datC S c n 0 (fun x => x) [.I 1 S.o 0 0 0] 0x1fffffffffffffffffffffffffffff0000 0 u v
/-- **The test of the labels of closing rows**: powers of the 11 lines from -5 to 8, of the other
variables from -5 to 0, family below `F`. -/
noncomputable def closeU (F n u : ℕ) : Bool :=
  (fun on => Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (Nat.beq (Nat.land (Nat.add u (Nat.mul on (Nat.sub 0x807777776f6f6f6f6f6f6f6f6f6f6f
    (Nat.shiftLeft F 112)))) (Nat.mul o128 0x808080808080808080808080808080)) 0)
    (Nat.beq (Nat.land (Nat.add u (Nat.mul on 0x7d7d7d7d7d7d7d7d7d7d7d7d7d7d))
      (Nat.mul o128 0x8080808080808080808080808080)) (Nat.mul on 0x8080808080808080808080808080)))
    (Nat.beq (Nat.land u (Nat.mul o128 0xff808080808080808080808080808080)) 0)) (Nat.ble n 32))
      (Nat.ble F 32)) (Nat.mod o128 (Nat.pow 2 (Nat.mul 128 n)))

/-! ### 4. Moves: one test for each change of the momenta, one short test for each chunk -/
/-- a change of the momenta, prepared: the forms as polynomials at the parameter 1, `l1 = Σ 256^a`
over its lines, the map of the labels of the lines -/
structure Mv where
  m : Chg
  fs : List (List Ft)
  l1 : ℕ
  gb : ℕ
  grp : List (ℕ × ℕ × ℕ)
/-- key and coefficient of a term of a form -/
def Ft.kc : Ft → ℕ × ℤ
  | .p k m => (k, (m : ℤ) + 1)
  | .n k m => (k, -((m : ℤ) + 1))
/-- the key of the variable `i - 1`, of the constant for `i = 0` -/
def keyI (i : ℕ) : ℕ := if i = 0 then 0 else 256 ^ (i - 1) * 2 ^ 64
/-- **The test of a prepared change** (once for each change): `f0` is the number of the second
family. -/
def Mv.ok (M : Mv) (f0 : ℕ) : Bool :=
  decide (M.m.D = 1) && decide (M.m.gs.length = 14) && decide (M.fs.length = 14) &&
  decide (f0 < 32) &&
  ((List.range 14).all fun a => (M.m.form a).2.all fun u => decide (u.1 < 16)) &&
  ((List.range 14).all fun a => let f := (M.fs.getD a []).map Ft.kc; let g := (M.m.form a).2
    decide ((f.map Prod.fst).Pairwise (· < ·)) && (f.all fun u => (List.range 15).any fun i =>
      decide (u.1 = keyI i)) && decide ((f.map fun u => u.2.natAbs).sum ≤ 40) &&
    (List.range 15).all fun i => decide (((f.filter fun u => u.1 == keyI i).map Prod.snd).sum = if i
      = 0 then fcoef g 0 + fcoef g 1 else fcoef g (i + 1))) &&
  decide (M.l1 = ((List.range 14).map fun a => if (M.m.ls.map Prod.fst).contains a then 256 ^ a else
    0).sum) &&
  decide (M.gb / 2 ^ 128 = f0) && decide (M.gb % 2 ^ 16 = 0) && (M.grp.all fun u => decide
    (u.2.1 = 0 ∨ u.2.2 = 0) && decide (u.2.1 % 8 = 0 ∧ u.2.2 % 8 = 0) &&
    decide (u.1 = (((List.range 14).filter fun a => u.1 / 2 ^ (16 + 8 * a)
      % 256 == 255).map fun a => 255 * 2 ^ (16 + 8 * a)).sum + if u.2.1 = 0 ∧ u.2.2 = 0 then
      (2 ^ 24 - 1) * 2 ^ 146 else 0) &&
    (List.range 14).all fun a => u.1 / 2 ^ (16 + 8 * a) % 256 == 0 || (decide (u.2.2 ≤ 8 * a)
      && decide (8 * a + u.2.1 < 112 + u.2.2))) &&
  decide ((M.grp.filter fun u => u.2.1 == 0 && u.2.2 == 0).length = 1) &&
  ((List.range 14).all fun b => match srcs M.grp b with
    | [] => decide (M.gb / 2 ^ (16 + 8 * b) % 256 = 6) && !(M.m.ls.map Prod.snd).contains b
    | [a] => decide (M.gb / 2 ^ (16 + 8 * b) % 256 = 0) && M.m.ls.contains (a, b)
    | _ => false) &&
  M.m.ls.all fun w => decide (w.1 < 14 ∧ w.2 < 14)
/-- the powers of the numerators as digits of 4 bits -/
def wOf (is : List ℕ) : ℕ := (is.map fun a => 16 ^ a).sum
/-- all numerators are below 14 and not lines -/
noncomputable def isT (l1 : ℕ) (is : List ℕ) : Bool := List.rec true
  (fun a _ ih => Bool.rec false (Bool.rec false ih (Nat.beq (Nat.land
  (Nat.shiftRight l1 (Nat.mul 8 a)) 1) 0)) (Nat.ble a 13)) is
/-- `Σ_{a ∈ is} 256^a` -/
noncomputable def isB (is : List ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.add (Nat.pow 256 a) ih) is
/-- the bitwise "or" of all numbers of a list. -/
noncomputable def lorL (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.lor a ih) l
/-- Counts the entries of a list. -/
noncomputable def lenL {α : Type} (l : List α) : ℕ := List.rec 0 (fun _ _ ih => Nat.succ ih) l
/-- a chunk of moves with the numerators `is` -/
noncomputable def movD (S : StC) (M : Mv) (is : List ℕ) (c n u : ℕ) (v : VR) : Dat :=
  datC S c n 0 (imF S.st M.gb M.grp) (movS S.o M.fs is 1) 0x1fffffffffffffffffffffffffffff0000 0 u v
/-- **The test of a chunk of moves**: numerators, size of the coefficients, number of lanes; digits
of the lines from `|is|` to 15, the other digits `6 - power of the numerator`, family `f1`. -/
noncomputable def movT (M : Mv) (st f1 n : ℕ) (is : List ℕ) (u : ℕ) : Bool :=
  (fun l1 on s E => Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (Bool.rec false (Bool.rec false (Bool.rec false
    (Nat.beq (Nat.land (Nat.add u (Nat.mul on (Nat.mul l1 (Nat.sub 16 s))))
      (Nat.mul o128 (Nat.mul l1 16))) (Nat.mul on (Nat.mul l1 16)))
    (Nat.beq (Nat.land u (Nat.mul o128 (Nat.sub 0xffffffffffffffffffffffffffffffff
      (Nat.mul l1 15)))) (Nat.mul on (Nat.add (Nat.sub (Nat.mul (Nat.sub
      0x0101010101010101010101010101 l1) 6) (isB is)) (Nat.shiftLeft f1 112)))))
    (Nat.beq (Nat.land (lorL E) 0xffff0000ffff0000) 0)) (Bool.rec (Nat.ble 20 st) true
      (Nat.ble (Nat.succ (lenL E)) st))) (Nat.ble (lenL E) 1000)) (isT l1 is)) (Nat.ble s 6))
      (Bool.rec false (Nat.ble f1 31) (Nat.ble n 32)))
    M.l1 (Nat.mod o128 (Nat.pow 2 (Nat.mul 128 n))) (lenL is) (expT M.fs is)
end QED.FourLoop.GroupV.Relations
