/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

/-! # Packed states

A state is a list of blocks of records. A record is a lane of `w` bits: the value (`V` bits), then
the key (`K` bits: exponents of the scalar products, then the code: eleven bits of the blade, then
the digits of the open letters). A block has a head: a part of the code that all its records share
and that is not in the lanes.

All contributions of a step are found by the kernel and stand in one array. The hint of a step only
says in which order they are added. It can make the test fail, but it does not enter the value.

This definition is fixed since 2026-12-29. A change makes every compiled program and the proofs up
to `PackedReading` invalid; `PackedRefusals` has the cases that must stay refused. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedTest
/-- lane, value, key, bits of the exponents in the key, bits of a digit of the dimension -/
def w : Nat := nat_lit 296
def V : Nat := nat_lit 217
def K : Nat := nat_lit 79
def E : Nat := nat_lit 43
def bd : Nat := nat_lit 31
/-- the dimension: the values are polynomials in `d - 4` with digits of `bd` bits, taken at `d - 4 =
2 ^ bd` -/
def dm : Nat := nat_lit 2147483652
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft (nat_lit 1) n) (nat_lit 1)
/-- 1 in each of the lanes below `N`; `N` is the largest number of lanes in a step -/
def U (N : Nat) : Nat := Nat.div (low (Nat.mul N w)) (low w)
def VU (N : Nat) : Nat := Nat.mul (U N) (low V)
def KU (N : Nat) : Nat := Nat.mul (U N) (Nat.shiftLeft (low K) V)
def len (n : Nat) : Nat := Nat.mul n w
/-- the lanes `i < N` with `i &&& 2 ^ e = 0`, for `N` a power of 2; 0 if `2 ^ e` is not below `N`.
The first `2 ^ e` lanes, doubled until there are `N` lanes: a product of two long numbers would cost
more than all stages. -/
noncomputable def pat (N e : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (nat_lit 0)
  (Nat.rec (motive := fun _ => Nat) (U (Nat.shiftLeft (nat_lit 1) e)) (fun k ih =>
      Nat.add ih (Nat.shiftLeft ih (Nat.shiftLeft w (Nat.add (Nat.succ e) k))))
    (Nat.sub (Nat.log2 N) (Nat.succ e))) (Nat.ble (Nat.succ e) (Nat.log2 N))

/-! ### Data -/
/-- blocks: head, number of lanes, lanes -/
inductive Blk | nil | cons (c n x : Nat) (tl : Blk)
inductive NL | nil | cons (a : Nat) (tl : NL)
/-- stages of a network: the gap `2 ^ e` and the place `sh` of the switches -/
inductive SL | nil | cons (e sh : Nat) (tl : SL)
/-- regions: a head, its mask, lengths of the rows; or rows with the sum zero; or two parts, the
first with `m` lanes -/
inductive Reg | keep (c mu n : Nat) (rows : NL) | zero (n : Nat) (rows : NL) | node (m : Nat)
    (a b : Reg)
@[reducible] noncomputable def cif {α : Type} (b : Bool) (t e : α) : α :=
    Bool.rec (motive := fun _ => α) e t b

/-! ### Codes -/
/-- the digit of the letter `q` -/
def dig (q c : Nat) : Nat := Nat.land
    (Nat.shiftRight c (Nat.add (nat_lit 11) (Nat.mul (nat_lit 4) q))) (nat_lit 15)
def dh (q t : Nat) : Nat := Nat.shiftLeft t (Nat.add (nat_lit 11) (Nat.mul (nat_lit 4) q))
/-- the digits that go when the letter `q` with the digit `t` is closed -/
noncomputable def rem (q t : Nat) : Nat := cif (Nat.ble t (nat_lit 5)) (dh q t)
    (Nat.add (dh q t) (dh (Nat.sub t (nat_lit 8)) (Nat.add (nat_lit 8) q)))
/-- the number of the scalar product of two generators: 0-3 for (0,1)-(0,4), 4-7 for (1,1)-(1,4),
8-10, 11-12, 13 -/
noncomputable def place (i j : Nat) : Nat :=
  let a := cif (Nat.ble i j) i j; let b := cif (Nat.ble i j) j i
  Nat.sub (Nat.add (Nat.sub (Nat.mul (nat_lit 5) a) (Nat.div (Nat.mul a (Nat.sub a (nat_lit 1)))
      (nat_lit 2))) (Nat.sub b a)) (nat_lit 1)
noncomputable def gk (i j : Nat) : Nat := cif (Nat.beq (Nat.add i j) (nat_lit 0)) (nat_lit 0)
    (Nat.shiftLeft (nat_lit 1) (Nat.mul (nat_lit 3) (place i j)))
/-- the key of a contraction of the vector `e` with the letter `m` of the blade: with a generator,
with an index -/
noncomputable def kv (e m : Nat) : Nat := cif (Nat.ble (nat_lit 5) m)
    (Nat.shiftLeft (dh (Nat.sub m (nat_lit 5)) (Nat.succ e)) E) (gk e m)
/-- the same for the matrix of the index `q` -/
noncomputable def ko (q m : Nat) : Nat := cif (Nat.ble (nat_lit 5) m)
  (Nat.shiftLeft (Nat.add (dh q (Nat.add (nat_lit 3) m))
      (dh (Nat.sub m (nat_lit 5)) (Nat.add (nat_lit 8) q))) E) (Nat.shiftLeft (dh q (Nat.succ m)) E)

noncomputable def mem (v : NL) (m : Nat) : Bool := NL.rec (motive := fun _ => Bool) false
    (fun e _ ih => cif (Nat.beq e m) true ih) v
/-- the number of bits of the blade, for numbers below `2 ^ 14` -/
def grade (c : Nat) : Nat := Nat.mod
    (Nat.land (Nat.mul (Nat.land c (nat_lit 2047)) (nat_lit 35185445863425))
    (nat_lit 76861433640456465)) (nat_lit 15)
/-- the identity.  The kernel leaves its innermost loop here, which keeps the stack short. -/
def go (b : Bool) : Bool := b

/-! ### Tables
The keys that an instruction adds do not depend on the block, except for the head itself. -/
/-- numbers that are added to the lanes (`up`) or taken away (`dn`) -/
inductive DL | nil | up (d : Nat) (tl : DL) | dn (d : Nat) (tl : DL)
/-- for each letter of the blade: its bit, the changes if the bit is set, the changes if not -/
inductive Tab | nil | cons (b : Nat) (cut new : DL) (tl : Tab)
/-- tables for the values of a digit: digit, digits that go, bits of the blade that must be free,
table -/
inductive TL | nil | cons (t r mk : Nat) (tab : Tab) (tl : TL)
/-- the change of the key: the letter `m` goes and the key `key` comes -/
noncomputable def cutD (m key : Nat) (tl : DL) : DL :=
  let b := Nat.shiftLeft (nat_lit 1) (Nat.add E m)
  cif (Nat.ble b key) (.up (Nat.shiftLeft (Nat.sub key b) V) tl)
      (.dn (Nat.shiftLeft (Nat.sub b key) V) tl)
def newD (m : Nat) : DL := .up (Nat.shiftLeft (nat_lit 1) (Nat.add V (Nat.add E m))) .nil
/-- the bits of the blade that are not in `ls` -/
noncomputable def others (ls : NL) : Nat := NL.rec (motive := fun _ => Nat) (nat_lit 2047)
    (fun m _ ih => Nat.sub ih (Nat.shiftLeft (nat_lit 1) m)) ls
/-- `ls` is strictly decreasing with entries below `n` -/
noncomputable def falls (ls : NL) : Nat → Bool :=
  NL.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun m _ ih n =>
      cif (Nat.ble (Nat.succ m) n) (ih m) false) ls
/-- the list `ls` is right for a table: strictly decreasing, below 11, and it contains the letters
`v` that can be new -/
noncomputable def fine (v ls : NL) : Bool := cif (falls ls (nat_lit 11))
  (NL.rec (motive := fun _ => Bool) true (fun e _ ih => cif (mem ls e) ih false) v) false
/-- the product with the sum of the generators in `v`; `ls` are the letters that can occur, from the
last to the first -/
noncomputable def tabV (v ls : NL) (k : Tab → Bool) : Bool := cif (fine v ls)
  (NL.rec (motive := fun _ => (Tab → Bool) → Bool) (fun k => k .nil) (fun m _ ih k => ih fun t =>
    NL.rec (motive := fun _ => (DL → Bool) → Bool) (fun k => k .nil) (fun e _ ih k => ih fun l =>
        k (cutD m (kv e m) l)) v fun cut =>
      cif (mem v m) (k (.cons (Nat.shiftLeft (nat_lit 1) m) cut (newD m) t))
          (k (.cons (Nat.shiftLeft (nat_lit 1) m) cut .nil t))) ls k) false
/-- the product with the matrix of the new letter `q` -/
noncomputable def tabO (q : Nat) (ls : NL) (k : Tab → Bool) : Bool :=
    cif (fine (.cons (Nat.add (nat_lit 5) q) .nil) ls)
  (NL.rec (motive := fun _ => (Tab → Bool) → Bool) (fun k => k .nil) (fun m _ ih k => ih fun t =>
    cif (Nat.beq m (Nat.add (nat_lit 5) q))
        (k (.cons (Nat.shiftLeft (nat_lit 1) m) (cutD m (ko q m) .nil) (newD m) t))
      (k (.cons (Nat.shiftLeft (nat_lit 1) m) (cutD m (ko q m) .nil) .nil t))) ls k) false
/-- the bits that must be free for the new letter `m` -/
noncomputable def mask (m : Nat) (ls : NL) : Nat := Nat.add (others ls)
    (Nat.shiftLeft (nat_lit 1) m)
/-- the tables for the closing of the letter `q`, for the digits in `ts` -/
noncomputable def tabC (q : Nat) (ts ls : NL) (k : TL → Bool) : Bool :=
  NL.rec (motive := fun _ => (TL → Bool) → Bool) (fun k => k .nil) (fun t _ ih k => ih fun l =>
    cif (Nat.ble t (nat_lit 5)) (tabV (.cons (Nat.sub t (nat_lit 1)) .nil) ls fun a =>
        k (.cons t (rem q t) (others ls) a l))
      (tabO (Nat.sub t (nat_lit 8)) ls fun a =>
          k (.cons t (rem q t) (mask (Nat.sub t (nat_lit 3)) ls) a l))) ts k

/-! ### Contributions -/
/-- the lanes with the factor `p - q`; right for `p, q ≤ 2 ^ 66` -/
noncomputable def scale (N p q n x : Nat) : Nat :=
  cif (Nat.beq (Nat.add (Nat.mul (nat_lit 2) q) p) (nat_lit 1)) x
    (let m := low (len n)
     let v := Nat.land x (Nat.land m (VU N))
     let s := Nat.sub (Nat.add (Nat.mul v p) (Nat.shiftLeft (Nat.land m (U N))
         (Nat.add V (nat_lit 66)))) (Nat.mul v q)
     Nat.add (Nat.sub x v) (Nat.land s (Nat.land m (VU N))))
@[reducible] def KB := Blk → Bool
/-- a number of lanes and the lanes -/
@[reducible] def KN := Nat → Nat → Bool
/-- one copy of the `n` lanes `y` for each entry of `l`, put before the `m` lanes `z` -/
noncomputable def copies (n u y : Nat) (l : DL) : Nat → Nat → KN → Bool :=
  DL.rec (motive := fun _ => Nat → Nat → KN → Bool) (fun m z k => k m z)
    (fun d _ ih m z k => ih (Nat.add m n) (Nat.add (Nat.add y (Nat.mul u d))
        (Nat.shiftLeft z (len n))) k)
    (fun d _ ih m z k => ih (Nat.add m n) (Nat.add (Nat.sub y (Nat.mul u d))
        (Nat.shiftLeft z (len n))) k) l
/-- The letters from the last to the first: the changes `cut` if the bit is set, `new` if not and if
`nw` holds. The sign counts the set bits so far: the lanes `y1`, `y2` with the two signs change
their places. -/
noncomputable def sweep (c n u : Nat) (nw : Bool) (t : Tab) : Nat → Nat → Nat → Nat → KN → Bool :=
  Tab.rec (motive := fun _ => Nat → Nat → Nat → Nat → KN → Bool) (fun _ _ m z k => k m z)
      (fun b cut new _ ih y1 y2 m z k =>
    go (Nat.rec (motive := fun _ => Bool) (cif nw (copies n u y1 new m z fun m z => ih y1 y2 m z k)
        (ih y1 y2 m z k))
      (fun _ _ => copies n u y1 cut m z fun m z => ih y2 y1 m z k) (Nat.land c b))) t
/-- all changes of the table on a block of grade `gr`, up to the grade `g`; `x1`, `x2` are the lanes
with the factors `p - r` and `r - p`; with the block itself if `one` holds -/
noncomputable def moves (N g gr c n x1 x2 : Nat) (one : Bool) (t : Tab) (k : KN) : Bool :=
  cif (Nat.ble gr (Nat.succ g))
    (let u := Nat.land (low (len n)) (U N)
     let h := Nat.mul u (Nat.shiftLeft c (Nat.add E V))
     let y1 := Nat.add x1 h; let y2 := Nat.add x2 h
     sweep c n u (Nat.ble (Nat.succ gr) g) t y1 y2 (nat_lit 0) (nat_lit 0) fun m z =>
       cif one (cif (Nat.ble gr g) (k (Nat.add m n) (Nat.add y1 (Nat.shiftLeft z (len n)))) (k m z))
           (k m z))
    (k (nat_lit 0) (nat_lit 0))
/-- the sum of the digits of a factor below `2 ^ 66` -/
noncomputable def norm (p : Nat) : Nat :=
    Nat.add (Nat.add (Nat.land p (low bd)) (Nat.land (Nat.shiftRight p bd) (low bd)))
    (Nat.shiftRight p (nat_lit 62))
/-- its degree in `d - 4` -/
noncomputable def deg (p : Nat) : Nat :=
  cif (Nat.beq (Nat.shiftRight p bd) (nat_lit 0)) (nat_lit 0)
      (cif (Nat.beq (Nat.shiftRight p (nat_lit 62)) (nat_lit 0)) (nat_lit 1) (nat_lit 2))
/-- the bits `bd * j` for `j ≤ D` -/
noncomputable def comb (D : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 1)
      (fun j x => Nat.add x (Nat.shiftLeft (nat_lit 1) (Nat.mul bd (Nat.succ j)))) D
/-- `2 ^ b` in each digit up to `D` -/
noncomputable def offs (b D : Nat) : Nat := Nat.shiftLeft (comb D) b
/-- the bits that a value must not have after this number is added, if its digits up to `D` are
between `-2 ^ b` and `2 ^ b` and the others are zero -/
noncomputable def high (b D : Nat) : Nat := Nat.sub (low V) (Nat.mul (comb D) (low (Nat.succ b)))
/-- the values of the block have no power of `d - 4` above `D` -/
noncomputable def upto (N D n x : Nat) : Bool :=
  let m := low (len n); let u := Nat.land m (U N)
  Nat.beq (Nat.land (Nat.add (Nat.land x (Nat.land m (VU N))) (Nat.mul u (offs (nat_lit 29) D)))
      (Nat.mul u (high (nat_lit 29) D))) (nat_lit 0)
/-- the contraction of the letter `q` with itself: factor `dm - (grade - 1)`. The values must leave
one power of `d - 4` free for it; the other blocks of the register need not. -/
noncomputable def own (N g gr q c n x p r : Nat) (k : KN) : Bool :=
  cif (Nat.ble gr (Nat.succ g)) (cif (upto N (Nat.sub (nat_lit 5) (deg (Nat.lor p r))) n x)
    (let d := dm
     let h := Nat.sub gr (nat_lit 1)
     let c' := Nat.sub c (Nat.shiftLeft (nat_lit 1) (Nat.add (nat_lit 5) q))
     let a := Nat.add (Nat.mul p d) (Nat.mul r h); let b := Nat.add (Nat.mul r d) (Nat.mul p h)
     let s := Nat.land (grade (Nat.shiftRight (Nat.land c (nat_lit 2047)) (Nat.add (nat_lit 6) q)))
         (nat_lit 1)
     cif (Nat.beq (Nat.shiftRight (Nat.lor a b) (nat_lit 66)) (nat_lit 0))
       (k n (Nat.add (cif (Nat.beq s (nat_lit 0)) (scale N a b n x) (scale N b a n x))
           (Nat.mul (Nat.land (low (len n)) (U N)) (Nat.shiftLeft c' (Nat.add E V))))) false) false)
    (k (nat_lit 0) (nat_lit 0))
/-- The lanes fit into `n` lanes, the bits `f` of the code and the two guard bits of the key are
free, and the head has 35 bits. -/
noncomputable def ready (N f c n x : Nat) : Bool :=
  cif (Nat.beq (Nat.shiftRight x (len n)) (nat_lit 0))
      (cif (Nat.beq (Nat.shiftRight c (nat_lit 35)) (nat_lit 0))
    (Nat.beq (Nat.land x (Nat.mul (U N)
        (Nat.shiftLeft (Nat.add (Nat.add (Nat.shiftLeft f E)
        (Nat.shiftLeft (nat_lit 1) (Nat.sub E (nat_lit 1))))
        (Nat.shiftLeft (nat_lit 1) (Nat.sub K (nat_lit 1)))) V))) (nat_lit 0)) false) false
/-- the product with a monomial, for the blocks whose head has the bits `val` under `mask`: `up` is
added to the key and `dn` is taken from the head. The bits of `mask` must be free in the lanes. -/
noncomputable def mono (N mask val dn up p r c n x : Nat) (k : KN) : Bool :=
  cif (ready N mask c n x) (cif (Nat.beq (Nat.land c mask) val)
    (cif (Nat.ble dn c) (k n (Nat.add (scale N p r n x) (Nat.mul (Nat.land (low (len n)) (U N))
        (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.sub c dn) E) up) V)))) false)
    (k (nat_lit 0) (nat_lit 0))) false
/-- `ls`: the letters that can occur in the blade; `ts`: the digits that can occur for the closed
letter -/
inductive Ins | one | vec (v ls : NL) | opn (q : Nat) (ls : NL) | cls (q : Nat) (ts ls : NL) | mon
    (mask val dn up : Nat)
/-- the contributions of an instruction on a block, with the factor `p - r`, up to the grade `g` -/
@[reducible] def Act := (p r c n x : Nat) → KN → Bool
noncomputable def insA (N g : Nat) (i : Ins) (k : Act → Bool) : Bool :=
  Ins.rec (motive := fun _ => Bool)
    (k fun p r c n x k => cif (ready N (nat_lit 2047) c n x)
        (moves N g (grade c) c n (scale N p r n x) (nat_lit 0) true .nil k) false)
    (fun v ls => tabV v ls fun t => k fun p r c n x k => cif (ready N (nat_lit 2047) c n x)
        (cif (Nat.beq (Nat.land c (others ls)) (nat_lit 0))
      (moves N g (grade c) c n (scale N p r n x) (scale N r p n x) true t k) false) false)
    (fun q ls => tabO q ls fun t => k fun p r c n x k => cif (ready N (nat_lit 2047) c n x)
        (cif (Nat.beq (Nat.land c (mask (Nat.add (nat_lit 5) q) ls)) (nat_lit 0))
      (moves N g (grade c) c n (scale N p r n x) (scale N r p n x) false t k) false) false)
    (fun q ts ls => tabC q ts ls fun l => k fun p r c n x k =>
        cif (ready N (Nat.add (nat_lit 2047) (dh q (nat_lit 15))) c n x)
      (Nat.rec (motive := fun _ => Bool)
        (let t := dig q c;
          TL.rec (motive := fun _ => Bool) (cif (Nat.beq t (nat_lit 0)) (k (nat_lit 0) (nat_lit 0))
              false) (fun t' r' mk tab _ ih =>
            cif (Nat.beq t t') (cif (Nat.ble r' c) (cif (Nat.beq (Nat.land c mk) (nat_lit 0))
                (moves N g (grade c) (Nat.sub c r') n (scale N p r n x) (scale N r p n x) false tab
                k) false) false) ih) l)
        (fun _ _ => own N g (grade c) q c n x p r k)
            (Nat.land c (Nat.shiftLeft (nat_lit 1) (Nat.add (nat_lit 5) q)))) false)
    (fun mask val dn up => cif (Nat.beq (Nat.shiftRight up (Nat.sub K (nat_lit 1))) (nat_lit 0))
        (cif (Nat.beq (Nat.land up (Nat.shiftLeft (nat_lit 1) (Nat.sub E (nat_lit 1)))) (nat_lit 0))
      (k fun p r c n x k => mono N mask val dn up p r c n x k) false) false) i

/-! ### The array -/
/-- Neighbours are joined, the list turns round; `up`: the first of the two goes first. -/
noncomputable def pair (up : Bool) (l : Blk) : Bool → Nat → Nat → Blk → KB → Bool :=
  Blk.rec (motive := fun _ => Bool → Nat → Nat → Blk → KB → Bool)
    (fun h m y acc k => cif h (k (.cons (nat_lit 0) m y acc)) (k acc))
    (fun _ n x _ ih h m y acc k => go (cif h
      (ih false (nat_lit 0) (nat_lit 0) (.cons (nat_lit 0) (Nat.add m n)
          (cif up (Nat.add y (Nat.shiftLeft x (len m))) (Nat.add x (Nat.shiftLeft y (len n)))) acc)
          k)
      (ih true n x acc k))) l
/-- joined until there is one block -/
noncomputable def join (l : Blk) (k : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool → Blk → Bool) (fun _ _ => false) (fun _ ih up l =>
    Blk.rec (motive := fun _ => Bool) (k (nat_lit 0) (nat_lit 0)) (fun _ n x tl _ =>
      Blk.rec (motive := fun _ => Bool) (k n x) (fun _ _ _ _ _ => pair up l false (nat_lit 0)
          (nat_lit 0) .nil fun l => ih (Bool.not up) l) tl) l) (nat_lit 24) false l
/-- the network; the switches of a stage are bits of `ct` from the bit `sh` on, one for each lane.
Only the bits of the pattern count, so many stages and steps can have their switches in one number
`ct`. -/
noncomputable def net (N ct : Nat) (gs : SL) : Nat → Nat :=
  SL.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun e sh _ ih x =>
    let d := Nat.shiftLeft w e
    let f := Nat.land (Nat.shiftRight ct sh) (pat N e)
    let t := Nat.land (Nat.xor x (Nat.shiftRight x d)) (Nat.mul f (low w))
    ih (Nat.xor (Nat.xor x t) (Nat.shiftLeft t d))) gs
/-- rows with at most `n0` lanes are added; `k0` are the keys of the first row -/
noncomputable def rows (N n0 k0 : Nat) (l : NL) : Nat → Nat → (Nat → Nat → Bool) → Bool :=
  NL.rec (motive := fun _ => Nat → Nat → (Nat → Nat → Bool) → Bool) (fun z s k => k z s)
      (fun n _ ih z s k =>
    let m := low (len n)
    let r := Nat.land m z
    cif (Nat.ble n n0) (cif (Nat.beq (Nat.land (Nat.xor r k0) (Nat.land m (KU N))) (nat_lit 0))
      (ih (Nat.shiftRight z (len n)) (Nat.add s (Nat.land r (VU N))) k) false) false) l
noncomputable def size (l : NL) : Nat := NL.rec (motive := fun _ => Nat) (nat_lit 0) (fun _ _ ih =>
    Nat.succ ih) l
/-- The regions of the array `z`. In a kept region the keys have the code `c` under the mask `mu` of
35 bits, and the guard bits `E - 1` and `K - 1` are free. The digits of the new values are small:
`o` and `hi` are `offs b D` and `high b D`. A region has at most `R` rows after the first. -/
noncomputable def regs (N o hi R : Nat) (l : Reg) : Nat → Blk → KB → Bool :=
  Reg.rec (motive := fun _ => Nat → Blk → KB → Bool)
    (fun c mu n rs z acc k =>
      let m := low (len n)
      let u := Nat.land m (U N)
      let r := Nat.land m z
      let k0 := Nat.land r (KU N)
      let h := Nat.mul u (Nat.shiftLeft c (Nat.add V E))
      let g := Nat.add (Nat.add (Nat.shiftLeft mu E)
          (Nat.shiftLeft (nat_lit 1) (Nat.sub E (nat_lit 1))))
          (Nat.shiftLeft (nat_lit 1) (Nat.sub K (nat_lit 1)))
      cif (Nat.beq (Nat.shiftRight mu (nat_lit 35)) (nat_lit 0))
          (cif (Nat.beq (Nat.land k0 (Nat.mul u (Nat.shiftLeft g V))) h)
        (cif (Nat.ble (size rs) R) (rows N n k0 rs (Nat.shiftRight z (len n)) (Nat.land r (VU N))
            fun z s => cif (Nat.beq z (nat_lit 0))
          (let v := Nat.land s (Nat.land m (VU N))
           cif (Nat.beq (Nat.land (Nat.add v (Nat.mul u o)) (Nat.mul u hi)) (nat_lit 0))
            (go (k (.cons c n (Nat.add v (Nat.sub k0 h)) acc))) false) false) false) false) false)
    (fun n rs z acc k =>
      let m := low (len n)
      let r := Nat.land m z
      cif (Nat.ble (size rs) R) (rows N n (Nat.land r (KU N)) rs (Nat.shiftRight z (len n))
          (Nat.land r (VU N)) fun z s =>
        cif (Nat.beq z (nat_lit 0)) (cif (Nat.beq (Nat.land s (Nat.land m (VU N))) (nat_lit 0))
            (go (k acc)) false) false) false)
    (fun m _ _ iha ihb z acc k => ihb (Nat.shiftRight z (len m)) acc fun acc =>
        iha (Nat.land (low (len m)) z) acc k) l

/-! ### Programs -/
/-- registers: all digits are between `-2 ^ b` and `2 ^ b`, the degree in `d - 4` is at most `D` -/
inductive Env | nil | cons (b D : Nat) (t : Blk) (r : Env)
/-- the register `i`, counted from the last one -/
noncomputable def Env.get (r : Env) (i : Nat) (k : Nat → Nat → Blk → Bool) : Bool :=
  Env.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun b D t _ ih i =>
      Nat.rec (motive := fun _ => Bool) (k b D t) (fun j _ => ih j) i) r i
/-- sums of `(p - r) * instruction (register)` -/
inductive Sum | nil | cons (p r : Nat) (i : Ins) (reg : Nat) (tl : Sum)
/-- hint of a step: switches, stages, regions -/
inductive Hint | nil | mk (ct : Nat) (gaps : SL) (r : Reg)
/-- steps: largest grade, `b` and `D` of the new register, largest number of rows after the first,
sum, hint -/
inductive Prog | nil | cons (g b D R : Nat) (s : Sum) (h : Hint) (tl : Prog)
/-- The sums of `R + 1` contributions of a term have less than 31 bits, also after a number with `b`
bits is taken away, and no power of `d - 4` above 6. `f` is 7 for a closed letter: its factor is `(d
- 4) + (4 - h)`, `h ≤ 10`; `own` tests the degree for it. -/
noncomputable def room (b R p r b0 D0 f : Nat) : Bool :=
  cif (Nat.ble (Nat.add (Nat.mul (Nat.add R (nat_lit 2))
      (Nat.shiftLeft (Nat.mul (Nat.add (norm p) (norm r)) f) b0)) (Nat.shiftLeft (nat_lit 1) b))
      (low bd))
    (Nat.ble (Nat.add D0 (deg (Nat.lor p r))) (nat_lit 6)) false
noncomputable def roomI (b R p r b0 D0 : Nat) (i : Ins) : Bool :=
  Ins.rec (motive := fun _ => Bool) (room b R p r b0 D0 (nat_lit 1)) (fun _ _ => room b R p r b0 D0
      (nat_lit 1))
    (fun _ _ => room b R p r b0 D0 (nat_lit 1)) (fun _ _ _ => room b R p r b0 D0 (nat_lit 7))
    (fun _ _ _ _ => room b R p r b0 D0 (nat_lit 1)) i
/-- one piece of the array for each block -/
noncomputable def blocks (f : Act) (p r : Nat) (b : Blk) : Blk → KB → Bool :=
  Blk.rec (motive := fun _ => Blk → KB → Bool) (fun acc k => k acc) (fun c n x _ ih acc k =>
      go (f p r c n x fun m z => ih (.cons (nat_lit 0) m z acc) k)) b
noncomputable def sumA (N g b R : Nat) (e : Env) (s : Sum) : Blk → KB → Bool :=
  Sum.rec (motive := fun _ => Blk → KB → Bool) (fun acc k => k acc) (fun p r i j _ ih acc k =>
    cif (Nat.beq (Nat.shiftRight (Nat.lor p r) (nat_lit 66)) (nat_lit 0)) (e.get j fun b0 D0 t =>
        cif (roomI b R p r b0 D0 i)
      (insA N g i fun f => blocks f p r t acc fun acc => ih acc k) false) false) s
/-- a step with the claims `b`, `D` for the new register -/
noncomputable def step (N g b D R : Nat) (s : Sum) (h : Hint) (e : Env) (k : KB) : Bool :=
  cif (Nat.ble b (nat_lit 29)) (cif (Nat.ble D (nat_lit 6)) (sumA N g b R e s .nil fun l =>
      join l fun n x => cif (Nat.ble n N)
    (Hint.rec (motive := fun _ => Bool) (cif (Nat.beq x (nat_lit 0)) (k .nil) false)
      (fun ct gs r => regs N (offs b D) (high b D) R r (net N ct gs x) .nil k) h) false) false)
          false
noncomputable def run (N : Nat) (l : Prog) : Env → (Env → Bool) → Bool :=
  Prog.rec (motive := fun _ => Env → (Env → Bool) → Bool) (fun r k => k r)
    (fun g b D R s h _ ih e k => go (step N g b D R s h e fun t => ih (.cons b D t e) k)) l
noncomputable def same (a : Blk) : Blk → Bool := Blk.rec (motive := fun _ => Blk → Bool)
    (fun b => Blk.rec (motive := fun _ => Bool) true (fun _ _ _ _ _ => false) b)
  (fun c n x _ ih b => Blk.rec (motive := fun _ => Bool) false (fun c' n' x' t _ =>
      cif (Nat.beq c c') (cif (Nat.beq n n') (cif (Nat.beq x x') (ih t) false) false) false) b) a
/-- registers, their claims `b` and `D`, and the blocks that they must have at the end; there is
always one -/
inductive End | last (reg b D : Nat) (t : Blk) | cons (reg b D : Nat) (t : Blk) (tl : End)
/-- the register `i` is this one, also with its claims: another part of the program can start with
it -/
noncomputable def ends (r : Env) (i b D : Nat) (t : Blk) : Bool :=
  r.get i fun b' D' t' => cif (Nat.beq b b') (cif (Nat.beq D D') (same t' t) false) false
/-- no block has more than `N` lanes -/
noncomputable def small (N : Nat) (e : Env) : Bool := Env.rec (motive := fun _ => Bool) true
  (fun _ _ t _ ih => Blk.rec (motive := fun _ => Bool) ih (fun _ n _ _ ih =>
      cif (Nat.ble n N) ih false) t) e
/-- the run ends with these registers -/
noncomputable def test (N : Nat) (l : Prog) (e : Env) (z : End) : Bool :=
    cif (small N e) (run N l e fun r =>
  End.rec (motive := fun _ => Bool) (fun i b D t => ends r i b D t) (fun i b D t _ ih =>
      cif (ends r i b D t) ih false) z) false
/-- What a first register must satisfy: the lanes fit, the guard bits and the bits of the head are
free, the claims are right. For the first part of a program; the registers of the later parts have
it from the parts before. -/
noncomputable def good (N b D : Nat) (t : Blk) : Bool := cif (Nat.ble b (nat_lit 29))
    (cif (Nat.ble D (nat_lit 6))
  (Blk.rec (motive := fun _ => Bool) true (fun c n x _ ih => cif (Nat.ble n N)
      (cif (ready N c c n x)
    (cif (Nat.beq (Nat.land (Nat.add (Nat.land x (VU N)) (Nat.mul (U N) (offs b D)))
        (Nat.mul (U N) (high b D))) (nat_lit 0)) ih false) false) false) t) false) false
end QED.FourLoop.LineTrace.PackedTest
