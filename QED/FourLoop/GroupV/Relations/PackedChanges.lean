/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RecordKinds

/-!
# Packed Changes

Packed data and checks for changes of integration variables.
-/

@[expose] public section

/-! Changes of the momenta as packed numbers, with one fast test for `Mv.ok` and `Prob.ChgOk`.
A linear form in the momenta `z 0 .. z 4` is a number modulo `2^800` with the lanes of 32 bits `0,
1, 4, 9, 11` (all sums of two of these numbers are different), so that the product of two forms is
the product of the two
numbers: the coefficient of `z i * z j` stands in the lane `e i + e j`. The lanes 23 and 24 contain
the constant and the coefficient of the parameter. Negative numbers are complements modulo `2^800`.
-/
open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert Finset
namespace QED.FourLoop.GroupV.Relations
/-! ### 1. The hosts -/

/-- the lane of the momentum `i` -/
def eL (i : ℕ) : ℕ := [0, 1, 4, 9, 11].getD i 0

/-- an integer as a number modulo `2^800` -/
def toM (z : ℤ) : ℕ := (z % 2 ^ 800).toNat

/-- the form with the coefficients `u` -/
def packF (u : List ℤ) : ℕ := toM (((List.range 5).map fun i => u.getD i 0 * 2 ^ (32 * eL i)).sum)

/-- a variable of a host: coefficients of its two forms modulo `2^800`, and its constant in the
lanes 23 and 24 -/
structure HV where
  u : List ℕ
  v : List ℕ
  c : ℕ
  deriving DecidableEq

/-- a host: the variables; `q`: 16 numbers of 800 bits: the constant 1, the parameter, the 14
variables as polynomials; `p`: 14 numbers of 800 bits: the first forms; `l`: `Σ 256^b` over the
lines -/
structure HD where
  vs : List HV
  q : ℕ
  p : ℕ
  l : ℕ
  deriving DecidableEq

/-- Packs the linear coefficients and constant terms of a host variable. -/
def hvOf (w : Var) : HV :=
  ⟨(List.range 5).map fun i => toM (w.u.getD i 0),
   (List.range 5).map fun i => toM (w.v.getD i 0),
   toM (w.a * 2 ^ 736 + w.b * 2 ^ 768)⟩

/-- the polynomial of a variable -/
def qOf (w : Var) : ℕ := (packF w.u * packF w.v + toM (w.a * 2 ^ 736 + w.b * 2 ^ 768)) % 2 ^ 800

/-- the data of the host `k`, computed once for each host -/
def hdOf (k : ℕ) : HD :=
  let vs := (prob.sec k).vars
  ⟨vs.map hvOf,
   2 ^ 736 + 2 ^ 768 * 2 ^ 800 +
     ((List.range 14).map fun b => qOf (vs.getD b ⟨0, 0, [], []⟩) * 2 ^ (800 * (b + 2))).sum,
   ((List.range 14).map fun b => packF (vs.getD b ⟨0, 0, [], []⟩).u * 2 ^ (800 * b)).sum,
   ((List.range 14).map fun b =>
     if b < (prob.sec k).N ∧ (vs.getD b ⟨0, 0, [], []⟩).isLine 4 = true then 256 ^ b else 0).sum⟩

/-! ### 2. Packed changes -/

/-- A change of loop momenta, with biased entries in the matrices `x`, `y` and `C`.
The list `ls` gives the line pairs, and `ec` gives the biased external-square and parameter
coefficients. The fields `fs`, `l1`, `gb`, and `grp` carry the move data. -/
structure PC where
  k : ℕ
  k' : ℕ
  x : List ℕ
  y : List ℕ
  ls : List (ℕ × ℕ)
  E : ℕ
  C : List (List ℕ)
  ec : List (ℕ × ℕ)
  fs : List (List Ft)
  l1 : ℕ
  gb : ℕ
  grp : List (ℕ × ℕ × ℕ)

/-- the entries of a matrix -/
def matX (x : List ℕ) : List (List ℤ) :=
  x.map fun r => (List.range 5).map fun i => ((r / 2 ^ (32 * eL i) % 256 : ℕ) : ℤ) - 128

/-- the number of the entry of a table for a key: `keyI i ↦ i` -/
def ixK (key : ℕ) : ℕ := if key = 0 then 0 else (Nat.log2 key - 64) / 8 + 1

/-- one term of a form of `Chg`: number 0 is the constant, number 1 the parameter, `c + 2` the
variable `c` -/
def Ft.gs : Ft → ℕ × ℤ
  | .p k m => (if k = 0 then 0 else ixK k + 1, (m : ℤ) + 1)
  | .n k m => (if k = 0 then 0 else ixK k + 1, -((m : ℤ) + 1))

/-- the change in the form of the library; the forms at the parameter 1 give the constant as sum of
the constant and the coefficient of the parameter -/
def PC.chg (p : PC) : Chg where
  k := p.k
  k' := p.k'
  X := matX p.x
  Y := matX p.y
  ls := p.ls
  E := p.E
  C := p.C.map fun r => r.map fun z => (z : ℤ) - 128
  D := 1
  gs := (List.range 14).map fun a =>
    let u := p.ec.getD a (128, 128);
    ((u.1 : ℤ) - 128,
      (0, 128 - (u.2 : ℤ)) :: (1, (u.2 : ℤ) - 128) :: (p.fs.getD a []).map Ft.gs)

/-- Converts a packed change to the move data used by the certificate. -/
def PC.mv (p : PC) : Mv := ⟨p.chg, p.fs, p.l1, p.gb, p.grp⟩

/-! ### 3. The test, written for the kernel -/

/-- `2^800 - 1` -/
def lineMask : ℕ := Nat.sub (Nat.pow 2 800) 1

/-- `Σ 2^(32 e i)` -/
def lineOnes : ℕ :=
  Nat.add 1 (Nat.add (Nat.pow 2 32)
    (Nat.add (Nat.pow 2 128) (Nat.add (Nat.pow 2 288) (Nat.pow 2 352))))

/-- `2^800 - 128 lineOnes` -/
def lineBias : ℕ := Nat.sub (Nat.pow 2 800) (Nat.mul 128 lineOnes)

/-- `2^800 - 128` -/
def lineMinus : ℕ := Nat.sub (Nat.pow 2 800) 128

/-- The packed residue of `-z4^2 - t`, used to correct the external-square coefficient. -/
def lineSquare : ℕ := Nat.sub (Nat.pow 2 801) (Nat.add (Nat.pow 2 704) (Nat.pow 2 768))

/-- Conjunction expressed by Boolean recursion for reduction in the kernel. -/
noncomputable def andB (a b : Bool) : Bool := Bool.rec false b a

/-- `Σ u_j x_j` for the rows `x_j` with bias -/
noncomputable def dotN (u : List ℕ) : List ℕ → ℕ :=
  List.rec (fun _ => 0)
    (fun c _ ih X =>
      List.rec 0 (fun x X' _ => Nat.add (Nat.mul c (Nat.add x lineBias)) (ih X')) X) u

/-- the entry `i` of a row, modulo `2^800` -/
noncomputable def dgX (r e : ℕ) : ℕ := Nat.add (Nat.land (Nat.shiftRight r e) 255) lineMinus

/-- Decodes the five matrix-row entries as residues modulo the word base. -/
noncomputable def digX (r : ℕ) : List ℕ := [dgX r 0, dgX r 32, dgX r 128, dgX r 288, dgX r 352]

/-- five rows with entries below 256, the last one belongs to the external momentum -/
noncomputable def rowsOk (x : List ℕ) : Bool :=
  andB (Nat.beq (List.rec 0 (fun _ _ n => Nat.succ n) x) 5)
    (andB (List.rec true (fun r _ ih => andB (Nat.beq (Nat.land r (Nat.mul 255 lineOnes)) r) ih) x)
      (Nat.beq (List.rec 0 (fun r t ih => List.rec r (fun _ _ _ => ih) t) x)
        (Nat.add (Nat.mul 128 lineOnes) (Nat.pow 2 352))))

/-- `X Y = 1` -/
noncomputable def invOk (x y : List ℕ) : Bool :=
  List.rec (fun _ => true)
    (fun r _ ih es => List.rec false
      (fun e es' _ => andB (Nat.beq (Nat.land (dotN (digX r) y) lineMask) (Nat.pow 2 e))
          (ih es')) es)
    x [0, 32, 128, 288, 352]

/-- entry `i` of a packed list of numbers of 800 bits -/
noncomputable def at8 (q i : ℕ) : ℕ := Nat.land (Nat.shiftRight q (Nat.mul 800 i)) lineMask

/-- the variable `w` after the change -/
noncomputable def pull (w : HV) (x : List ℕ) : ℕ := Nat.add (Nat.mul (dotN w.u x) (dotN w.v x)) w.c

/-- Reads a packed host variable by index, using zero when it is absent. -/
noncomputable def hvN (l : List HV) : ℕ → HV :=
  List.rec (fun _ => ⟨[], [], 0⟩) (fun a _ ih n => Nat.rec a (fun m _ => ih m) n) l

/-- lines: numbers below 14, no number twice, the line `b` is a line of the second host, and the
variables agree; `s`, `t`: the lines before, as `Σ 256^a` -/
noncomputable def linesOk (vs : List HV) (q l : ℕ) (x : List ℕ) (ls : List (ℕ × ℕ)) :
    ℕ → ℕ → Bool :=
  List.rec (fun _ _ => true)
    (fun w _ ih s t =>
      andB (Nat.ble w.1 13) (andB (Nat.ble w.2 13)
        (andB (Nat.beq (Nat.land (Nat.shiftRight s (Nat.mul 8 w.1)) 1) 0)
          (andB (Nat.beq (Nat.land (Nat.shiftRight t (Nat.mul 8 w.2)) 1) 0)
            (andB (Nat.beq (Nat.land (Nat.shiftRight l (Nat.mul 8 w.2)) 1) 1)
              (andB (Nat.beq (Nat.land (pull (hvN vs w.1) x) lineMask) (at8 q (Nat.add w.2 2)))
                (ih (Nat.add s (Nat.pow 256 w.1)) (Nat.add t (Nat.pow 256 w.2)))))))) ) ls

/-- `Σ_j C_j u_j` for the first forms of the lines -/
noncomputable def spanS (p : ℕ) (c : List ℕ) : List (ℕ × ℕ) → ℕ :=
  List.rec (fun _ => 0)
    (fun z _ ih ls =>
      List.rec 0 (fun w ls' _ => Nat.add (Nat.mul (Nat.add z lineMinus) (at8 p w.2)) (ih ls')) ls) c

/-- the lines span the loop momenta: `C U = E` modulo the external momentum -/
noncomputable def spanN (p E : ℕ) (ls : List (ℕ × ℕ)) (C : List (List ℕ)) : Bool :=
  andB (Nat.ble 1 E)
    (andB (Nat.ble E 100)
      (List.rec (fun es => List.rec true (fun _ _ _ => false) es)
        (fun c _ ih es => List.rec false
          (fun e es' _ =>
            andB (List.rec true (fun z _ i => andB (Nat.ble z 255) i) c)
              (andB (Nat.beq (Nat.land (spanS p c ls) (Nat.sub (Nat.pow 2 352) 1))
                (Nat.mul E (Nat.pow 2 e))) (ih es'))) es)
        C [0, 32, 128, 288]))

/-- a guess of the number `i` with `key = keyI i` (the remainders of the 15 keys modulo 47 are
different); the guess is tested where it is used -/
noncomputable def ixF (key : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight
    0xe00080000000c0300010d0000000000000b050009000a000000020607000004000000
    (Nat.mul 8 (Nat.mod key 47))) 255

/-- The terms of a form `f` are added as polynomials to `acc`, then `k` is asked; the keys ascend
from `lo` on, are keys of variables, the sum of the coefficients is at most `m` -/
noncomputable def formS (q : ℕ) (f : List Ft) : ℕ → ℕ → (ℕ → Bool) → ℕ → Bool :=
  List.rec (fun _ _ k acc => k acc) (fun a _ ih lo m k acc => Ft.rec
    (fun key z => (fun i =>
      andB (Nat.ble lo key) (andB (Nat.ble i 14)
        (andB (Nat.beq key
          (Bool.rec (Nat.mul (Nat.pow 256 (Nat.sub i 1)) 0x10000000000000000) 0 (Nat.beq i 0)))
          (andB (Nat.ble (Nat.succ z) m)
            (ih (Nat.succ key) (Nat.sub m (Nat.succ z)) k
              (Nat.add acc (Nat.mul (Nat.succ z)
                (at8 q (Bool.rec (Nat.succ i) 0 (Nat.beq i 0))))))))))
      (ixF key))
    (fun key z => (fun i =>
      andB (Nat.ble lo key) (andB (Nat.ble i 14)
        (andB (Nat.beq key
          (Bool.rec (Nat.mul (Nat.pow 256 (Nat.sub i 1)) 0x10000000000000000) 0 (Nat.beq i 0)))
          (andB (Nat.ble (Nat.succ z) m)
            (ih (Nat.succ key) (Nat.sub m (Nat.succ z)) k
              (Nat.add acc (Nat.mul (Nat.sub (Nat.pow 2 800) (Nat.succ z))
                (at8 q (Bool.rec (Nat.succ i) 0 (Nat.beq i 0))))))))))
      (ixF key)) a) f

/-- the forms of the variables from the number `a` on: a line has the empty form, for the others the
pulled form plus `e` times the external square is the sum of the terms; the coefficient of the
parameter is `c.2 - 128` -/
noncomputable def formsOk (q l1 : ℕ) (x : List ℕ) (vs : List HV) :
    List (ℕ × ℕ) → List (List Ft) → ℕ → Bool :=
  List.rec
    (fun ec fs a =>
      andB (Nat.beq a 14)
        (List.rec (List.rec true (fun _ _ _ => false) fs) (fun _ _ _ => false) ec))
    (fun w _ ih ec fs a => List.rec false (fun c ec' _ => List.rec false (fun f fs' _ =>
      andB (Bool.rec
        (andB (Nat.ble c.1 255) (andB (Nat.ble c.2 255)
          (formS q f 0 40
            (fun r => Nat.beq (Nat.land r lineMask)
              (Nat.land (Nat.add (pull w x) (Nat.mul (Nat.add c.1 lineMinus) lineSquare)) lineMask))
            (Nat.mul (Nat.add c.2 lineMinus) (Nat.sub (Nat.pow 2 768) (Nat.pow 2 736))))))
        (List.rec true (fun _ _ _ => false) f)
        (Nat.beq (Nat.land (Nat.shiftRight l1 (Nat.mul 8 a)) 1) 1))
        (ih ec' fs' (Nat.succ a))) fs) ec) vs

/-- Sums a function over the line pairs. -/
noncomputable def lsumN (ls : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) : ℕ :=
  List.rec 0 (fun w _ ih => Nat.add (f w) ih) ls

/-- Checks the shift and packed source mask recorded by each group of lines. -/
noncomputable def grpOk (ls : List (ℕ × ℕ)) (grp : List (ℕ × ℕ × ℕ)) : Bool :=
  List.rec true (fun u _ ih =>
    andB (Nat.beq (Nat.mul u.2.1 u.2.2) 0)
      (andB (Nat.beq (Nat.land (Nat.add u.2.1 u.2.2) 7) 0)
        (andB (Nat.beq u.1
          (Nat.add (Nat.mul 0xff0000
            (lsumN ls fun w => Bool.rec 0 (Nat.pow 256 w.1)
              (Nat.beq (Nat.add (Nat.mul 8 w.1) u.2.1) (Nat.add (Nat.mul 8 w.2) u.2.2))))
            (Bool.rec 0 (Nat.shiftLeft 0xffffff 146) (Nat.beq (Nat.add u.2.1 u.2.2) 0)))) ih))) grp

/-- Sums the packed source masks of the groups. -/
noncomputable def grpS (grp : List (ℕ × ℕ × ℕ)) : ℕ := List.rec 0 (fun u _ ih => Nat.add u.1 ih) grp

/-- **The test of a change**, `H`, `H'` the data of the two hosts. -/
noncomputable def PC.okF (p : PC) (H H' : HD) (f0 : ℕ) : Bool :=
  andB (Nat.ble f0 31)
    (andB (rowsOk p.x) (andB (rowsOk p.y) (andB (invOk p.x p.y)
      (andB (linesOk H.vs H'.q H'.l p.x p.ls 0 0) (andB (spanN H'.p p.E p.ls p.C)
        (andB (Nat.beq p.l1 (lsumN p.ls fun w => Nat.pow 256 w.1))
          (andB (formsOk H'.q p.l1 p.x H.vs p.ec p.fs 0)
            (andB (Nat.beq p.gb (Nat.shiftLeft
              (Nat.add (Nat.mul 6 (Nat.sub 0x0101010101010101010101010101
                (lsumN p.ls fun w => Nat.pow 256 w.2))) (Nat.shiftLeft f0 112)) 16))
              (andB (grpOk p.ls p.grp)
                (andB (Nat.ble (List.rec 0 (fun _ _ n => Nat.succ n) p.grp) 60)
                  (Nat.beq (grpS p.grp)
                    (Nat.add (Nat.mul 0xff0000 p.l1) (Nat.shiftLeft 0xffffff 146)))))))))))))
end QED.FourLoop.GroupV.Relations
