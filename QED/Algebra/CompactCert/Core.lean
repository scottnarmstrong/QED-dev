/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

/-!
# Compact certificates for reductions: the functions the kernel evaluates

A reduction by integration by parts is an identity `Σᵢ yᵢ Rᵢ = 0` between formal sums of index
vectors, with multipliers `yᵢ ∈ ℤ[x₀, x₁, x₂]` and rows `Rᵢ` obtained from a few relation templates
at chosen seeds. The certificate stores the matrix by columns (one column for each index vector)
and only a few of the multipliers; the kernel recovers the others by division, and then checks
every column. This module holds the functions which the kernel evaluates. They use only the core
library, and the soundness is proved in `QED.Algebra.CompactCert.Arith`,
`Pass`, `Label`, `Link` and `Reduction`.

* **Arithmetic.** A polynomial is represented by its value at one large point
  `(2^W, 2^(W (D+1)), 2^(W (D+1) (E+1)))`, modulo `M = 2^(W (D+1) (E+1) (F+1))`. Whatever number `g`
  is found for a multiplier, `Cfg.norm` replaces it by the value of a polynomial with coefficients
  of `H` bits in the box `D × E × F`. So the way in which `g` was found needs no proof.
* **Link.** `linkCol` checks that every entry of a column is the entry of the row given by the
  template, `kept` counts the entries which do not vanish, and `sortedL` shows that the columns have
  different labels. If the counts agree, no entry is missing.

The kernel reduces these functions directly: they are written with recursors and the operations of
`Nat` which it computes with binary numbers. An index is first evaluated to a literal (`force`), so
that a repeated look-up is found in the cache of the kernel. Literals are written `nat_lit n`,
which avoids the unfolding of an `OfNat` instance at each use.
-/

@[expose] public section

namespace QED.Algebra.CompactCert

noncomputable section

/-! ### Control and look-up -/

/-- `cif b then t else e`: the case distinction by the recursor of `Bool`, which the kernel reduces
in one step. -/
macro "cif " b:term " then " t:term " else " e:term : term =>
  `(Bool.rec (motive := fun _ => _) $e $t $b)

/-- `f n`, where the kernel first evaluates `n` to a literal. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f (nat_lit 0)) (fun k _ => f (Nat.succ k)) n

/-- A binary tree of numbers. In `node m a b` the entries of `a` have the indices below `m`. -/
inductive Tree where
  /-- One entry. -/
  | leaf (w : Nat)
  /-- The entries of `a`, followed by those of `b`. -/
  | node (m : Nat) (a b : Tree)

/-- The tree with eight given entries. -/
def t8 (a b c d e f g h : Nat) : Tree :=
  .node (nat_lit 4) (.node (nat_lit 2) (.node (nat_lit 1) (.leaf a) (.leaf b))
      (.node (nat_lit 1) (.leaf c) (.leaf d)))
    (.node (nat_lit 2) (.node (nat_lit 1) (.leaf e) (.leaf f))
      (.node (nat_lit 1) (.leaf g) (.leaf h)))

/-- `f` applied to the entry of index `i`. The index in a subtree is evaluated, so that a look-up in
the same subtree is found in the cache, also if it is now a part of a larger tree. -/
def Tree.get {α : Type} (f : Nat → α) (t : Tree) : Nat → α :=
  Tree.rec (motive := fun _ => Nat → α) (fun w _ => f w)
    (fun m _ _ l r i => cif Nat.ble (Nat.succ i) m then l i else force (Nat.sub i m) r) t

/-- All entries satisfy `p`. -/
def Tree.all (p : Nat → Bool) (t : Tree) : Bool :=
  Tree.rec (motive := fun _ => Bool) p (fun _ _ _ l r => Bool.and l r) t

/-- The sum of `f` over the entries. -/
def Tree.sum (f : Nat → Nat) (t : Tree) : Nat :=
  Tree.rec (motive := fun _ => Nat) f (fun _ _ _ l r => Nat.add l r) t

/-- The numbers `m` in the nodes are the sizes of the left subtrees. -/
def Tree.wf (t : Tree) : Bool :=
  Tree.rec (motive := fun _ => Bool) (fun _ => true)
    (fun m a _ l r => Bool.and (Nat.beq m (a.sum fun _ => nat_lit 1)) (Bool.and l r)) t

/-! ### Arithmetic -/

/-- The numbers derived from the dimensions `W, H, D, E, F` (see `Cfg.make`). -/
structure Cfg where
  /-- `2^H - 1` in every slot of the box. -/
  mask : Nat
  /-- `2^(H-1)` in every slot of the box. -/
  bias : Nat
  /-- The modulus. -/
  M : Nat
  /-- `2 M`. -/
  M2 : Nat
  /-- `M - bias`. -/
  comp : Nat
  /-- The value of the first variable. -/
  x0 : Nat
  /-- The value of the second variable. -/
  x1 : Nat
  /-- The value of the third variable. -/
  x2 : Nat

/-- `Σ_{i < n} 2^(k i)`. -/
def rep (k n : Nat) : Nat :=
  Nat.div (Nat.pred (Nat.shiftLeft (nat_lit 1) (Nat.mul k n)))
    (Nat.pred (Nat.shiftLeft (nat_lit 1) k))

/-- The first stride, `W (D+1)` bits. -/
def str1 (W D : Nat) : Nat := Nat.mul W (Nat.succ D)

/-- The second stride. -/
def str2 (W D E : Nat) : Nat := Nat.mul (str1 W D) (Nat.succ E)

/-- The number of bits of the modulus. -/
def str3 (W D E F : Nat) : Nat := Nat.mul (str2 W D E) (Nat.succ F)

/-- One in every slot of the box. -/
def ones (W D E F : Nat) : Nat :=
  Nat.mul (rep W D) (Nat.mul (rep (str1 W D) E) (rep (str2 W D E) F))

/-- The dimensions of the encoding of polynomials. -/
structure Box where
  /-- The bits of a slot. -/
  W : Nat
  /-- The bits of a coefficient of a multiplier. -/
  H : Nat
  /-- The number of powers of the first variable in a multiplier. -/
  D : Nat
  /-- The number of powers of the second variable. -/
  E : Nat
  /-- The number of powers of the third variable. -/
  F : Nat

/-- The constants for slots of `W` bits, coefficients of `H` bits and the box `D × E × F`. -/
def Cfg.make (W H D E F : Nat) : Cfg where
  mask := Nat.mul (Nat.pred (Nat.shiftLeft (nat_lit 1) H)) (ones W D E F)
  bias := Nat.mul (Nat.shiftLeft (nat_lit 1) (Nat.pred H)) (ones W D E F)
  M := Nat.shiftLeft (nat_lit 1) (str3 W D E F)
  M2 := Nat.mul (nat_lit 2) (Nat.shiftLeft (nat_lit 1) (str3 W D E F))
  comp := Nat.sub (Nat.shiftLeft (nat_lit 1) (str3 W D E F))
    (Nat.mul (Nat.shiftLeft (nat_lit 1) (Nat.pred H)) (ones W D E F))
  x0 := Nat.shiftLeft (nat_lit 1) W
  x1 := Nat.shiftLeft (nat_lit 1) (str1 W D)
  x2 := Nat.shiftLeft (nat_lit 1) (str2 W D E)

/-- The conditions on the widths: `1 ≤ H` and `H + 15 ≤ W`. -/
def Box.ok (P : Box) : Bool := Bool.and (Nat.ble 1 P.H) (Nat.ble (P.H + 15) P.W)

/-- The constants of a box. -/
def Box.cfg (P : Box) : Cfg := Cfg.make P.W P.H P.D P.E P.F

/-- The residue modulo `M` of the value of the polynomial read off from `g`: its coefficients are
the `H` lowest bits of the slots of the box, minus `2^(H-1)`. -/
def Cfg.norm (c : Cfg) (g : Nat) : Nat := Nat.add (Nat.land c.mask g) c.comp

/-- The digit of 16 bits of `a` at the bit `i`. The four digits of a word for an affine form are
its coefficients (constant, `x₀`, `x₁`, `x₂`) plus `2^15`. -/
def dig (a i : Nat) : Nat := Nat.mod (Nat.shiftRight a i) (nat_lit 65536)

/-- The value `g 0 + g 16 x₀ + g 32 x₁ + g 48 x₂`. -/
def Cfg.part (c : Cfg) (g : Nat → Nat) : Nat :=
  Nat.add (Nat.add (g (nat_lit 0)) (Nat.mul (g (nat_lit 16)) c.x0))
    (Nat.add (Nat.mul (g (nat_lit 32)) c.x1) (Nat.mul (g (nat_lit 48)) c.x2))

/-- The value of the positive part of an affine form. -/
def Cfg.pos (c : Cfg) (a : Nat) : Nat := c.part fun i => Nat.sub (dig a i) (nat_lit 32768)

/-- The value of the negative part of an affine form. -/
def Cfg.neg (c : Cfg) (a : Nat) : Nat := c.part fun i => Nat.sub (nat_lit 32768) (dig a i)

/-- A boxed function. As the argument of a recursor it is evaluated once and then cached. -/
inductive Fn where
  /-- The box. -/
  | mk (f : Nat → Nat)

/-- Multiplication of a residue by the affine form `a`, up to a multiple of the modulus. -/
def Cfg.fn (c : Cfg) (a : Nat) : Fn :=
  cif Nat.beq (c.neg a) (nat_lit 0) then
    (cif Nat.beq (c.pos a) (nat_lit 1) then .mk fun v => v else .mk fun v => Nat.mul (c.pos a) v)
  else cif Nat.beq (c.pos a) (nat_lit 0) then
    (cif Nat.beq (c.neg a) (nat_lit 1) then .mk fun v => Nat.sub c.M2 v
      else .mk fun v => Nat.mul (c.neg a) (Nat.sub c.M2 v))
  else
  .mk fun v => Nat.add (Nat.mul (c.pos a) v) (Nat.mul (c.neg a) (Nat.sub c.M2 v))

/-- The row number of an entry: the lowest 16 bits. -/
def eId (e : Nat) : Nat := Nat.mod e (nat_lit 65536)

/-- The number of the affine form of an entry: the next 8 bits. -/
def eCode (e : Nat) : Nat := Nat.mod (Nat.shiftRight e (nat_lit 16)) (nat_lit 256)

/-- The word without its first entry. -/
def eNext (e : Nat) : Nat := Nat.shiftRight e (nat_lit 24)

/-- One product, for the table `T` of affine forms and the bank `v`. -/
def term (T : Nat → Fn) (v : Nat → Nat) (e : Nat) : Nat :=
  force (eCode e) fun a => Fn.rec (motive := fun _ => Nat)
    (fun f => force (eId e) fun i => f (v i)) (T a)

/-- The sum over `n` entries. -/
def dot (T : Nat → Fn) (v : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => nat_lit 0)
    (fun _ ih e => Nat.add (term T v e) (ih (eNext e))) n

/-- The number of entries of a column: the lowest 8 bits. The entries of 24 bits follow, and then
the label. -/
def cLen (a : Nat) : Nat := Nat.mod a (nat_lit 256)

/-- The entries of a column. -/
def cEnt (a : Nat) : Nat := Nat.shiftRight a (nat_lit 8)

/-- The label of a column. -/
def cLab (a : Nat) : Nat :=
  Nat.shiftRight a (Nat.add (nat_lit 8) (Nat.mul (nat_lit 24) (cLen a)))

/-- The arithmetic check of a column: the products cancel modulo `M`. -/
def colOk (c : Cfg) (T : Nat → Fn) (v : Nat → Nat) (a : Nat) : Bool :=
  Nat.beq (Nat.mod (dot T (fun i => c.norm (v i)) (cLen a) (cEnt a)) c.M) (nat_lit 0)

/-- The affine forms of the table have coefficients of absolute value at most 32, and are not
zero. -/
def codeOk (a : Nat) : Bool :=
  let ok := fun i => Bool.and (Nat.ble (dig a i) (nat_lit 32800))
    (Nat.ble (nat_lit 32736) (dig a i))
  Bool.and (Bool.and (ok (nat_lit 0)) (Bool.and (ok (nat_lit 16)) (Bool.and (ok (nat_lit 32))
    (ok (nat_lit 48))))) (Bool.and (Nat.blt a (Nat.shiftLeft (nat_lit 1) (nat_lit 64)))
      (Bool.not (Nat.beq a (nat_lit 9223512776490647552))))

/-! ### Unpacking the stored multipliers

Nothing is proved about these functions: the numbers which they give are only guesses. -/

/-- The lower `h` blocks (of `a` bits) in each of the groups of `2 h` blocks of `b` bits which
contain the first `n` blocks, repeated as in `R`. -/
def loMask (h a b n R : Nat) : Nat :=
  Nat.mul (Nat.pred (Nat.shiftLeft (nat_lit 1) (Nat.mul h a)))
    (Nat.mul R (rep (Nat.mul (Nat.mul (nat_lit 2) h) b)
      (Nat.succ (Nat.div (Nat.pred n) (Nat.mul (nat_lit 2) h)))))

/-- Moves `n` blocks of `a` bits to the distance `b`, for `n ≤ 2^lev`, by halving. -/
def spread (lev a b n R : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
    (fun k ih x => force (Nat.shiftLeft (nat_lit 1) k) fun h => cif Nat.ble n h then ih x else
      let l := Nat.land x (loMask h a b n R)
      ih (Nat.add l (Nat.shiftLeft (Nat.sub x l) (Nat.mul h (Nat.sub b a))))) lev

/-- `j` bits of `a` at the bit `i`. -/
def cut (a i j : Nat) : Nat := Nat.mod (Nat.shiftRight a i) (Nat.shiftLeft (nat_lit 1) j)

/-- `bias + r (p - o)` for the polynomial `p - o` packed in `a`: the width `w` and three lengths,
8 bits each, and then the coefficients, `w` bits each, plus `2^(w-1)`. -/
def unpack (W s t bias r a : Nat) : Nat :=
  force (cut a (nat_lit 0) (nat_lit 8)) fun w => force (cut a (nat_lit 8) (nat_lit 8)) fun i =>
  force (cut a (nat_lit 16) (nat_lit 8)) fun j => force (cut a (nat_lit 24) (nat_lit 8)) fun k =>
  let rk := rep t k
  let rj := Nat.mul (rep s j) rk
  Nat.sub (Nat.add bias (Nat.mul r (spread (nat_lit 7) w W i rj
    (spread (nat_lit 7) (Nat.mul w i) s j rk
      (spread (nat_lit 7) (Nat.mul (Nat.mul w i) j) t k (nat_lit 1)
        (Nat.shiftRight a (nat_lit 32)))))))
    (Nat.mul r (Nat.mul (Nat.shiftLeft (nat_lit 1) (Nat.pred w)) (Nat.mul (rep W i) rj)))

/-- A product of powers of the numbers `f p`, `p ∈ ps`; the exponents are the digits of 4 bits. -/
def powers (f : Nat → Nat) (ps : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => nat_lit 1)
    (fun p _ ih e => cif Nat.beq e (nat_lit 0) then nat_lit 1 else
      force (Nat.mod e (nat_lit 16)) fun n => cif Nat.beq n (nat_lit 0)
        then ih (Nat.shiftRight e (nat_lit 4))
        else Nat.mul (Nat.pow (f p) n) (ih (Nat.shiftRight e (nat_lit 4)))) ps

/-- A stored multiplier: 16 bits for the number of a factor, 96 bits for an integer factor, and a
packed polynomial. -/
def stored (W s t bias : Nat) (fac : Nat → Nat) (a : Nat) : Nat :=
  unpack W s t bias (Nat.mul (force (cut a (nat_lit 0) (nat_lit 16)) fac)
    (cut a (nat_lit 16) (nat_lit 96))) (Nat.shiftRight a (nat_lit 112))

/-! ### The link between the matrix and the relations -/

/-- A term of a relation template: the shift `sh` of the index vector `n`, and the coefficient
`Σ c n_j x_i` over the entries `(i, j, c)` of `lin`. Here `x_i` is `1` or one of the three variables
(`i = 0, 1, 2, 3`), and `n_j` is a component of `n` or, if `j` is its length, the constant `1`. -/
structure Term where
  /-- The number of the relation. -/
  op : Nat
  /-- The shift. -/
  sh : List Int
  /-- The coefficient. -/
  lin : List (Nat × Nat × Int)

/-- `Σ_j (sh_j + 6) 16^j`. -/
def shPack (sh : List Int) : Nat :=
  List.rec (nat_lit 0) (fun s _ ih => Nat.add (Int.toNat (Int.add s (Int.ofNat (nat_lit 6))))
    (Nat.mul (nat_lit 16) ih)) sh

/-- `Σ_{j < N} 6 · 16^j`, the index vector zero. -/
def zeroLab (N : Nat) : Nat :=
  Nat.rec (nat_lit 0) (fun _ ih => Nat.add (nat_lit 6) (Nat.mul (nat_lit 16) ih)) N

/-- `16^N`. -/
def lim (N : Nat) : Nat := Nat.shiftLeft (nat_lit 1) (Nat.mul (nat_lit 4) N)

/-- The number which identifies a term: `key + 16^N - label` for its entries. -/
def Term.delta (N : Nat) (t : Term) : Nat :=
  Nat.sub (Nat.add (Nat.mul (Nat.succ t.op) (lim N)) (zeroLab N)) (shPack t.sh)

/-- The digit `j` of the packed index vector `k`. -/
def digit (k j : Nat) : Nat :=
  Nat.mod (Nat.shiftRight k (Nat.mul (nat_lit 4) j)) (nat_lit 16)

/-- The digits of the index vector on which the coefficient depends. -/
def Term.mask (N : Nat) (t : Term) : Nat :=
  List.rec (nat_lit 0) (fun u _ ih => cif Nat.blt u.2.1 N
    then Nat.lor (Nat.shiftLeft (nat_lit 15) (Nat.mul (nat_lit 4) u.2.1)) ih else ih) t.lin

/-- `2^15` in four digits of 16 bits: the word of the form zero. -/
def zeroCode : Nat := nat_lit 9223512776490647552

/-- The word of the coefficient at the index vector packed as `k`. -/
def Term.code (N : Nat) (t : Term) (k : Nat) : Nat :=
  Int.toNat (List.rec (motive := fun _ => Int) (Int.ofNat zeroCode) (fun u _ ih =>
    Int.add (Int.mul (Int.mul u.2.2 (Int.ofNat (Nat.shiftLeft (nat_lit 1)
        (Nat.mul (nat_lit 16) u.1))))
      (cif Nat.blt u.2.1 N then Int.subNatNat (digit k u.2.1) (nat_lit 6)
        else Int.ofNat (nat_lit 1))) ih) t.lin)

/-- The word of the coefficient, by a look-up in the cache of the kernel. -/
def Term.codeAt (N : Nat) (t : Term) (k : Nat) : Nat :=
  force (Nat.land k (t.mask N)) fun m => t.code N m

/-- A boxed term, or nothing. -/
def findT (N : Nat) (ts : List Term) (d : Nat) : Option Term :=
  List.rec none (fun t _ ih => cif Nat.beq (t.delta N) d then some t else ih) ts

/-- The bit 3 of digit `j` is set if component `j` of the index vector packed as `l` is positive. -/
def sector (N l : Nat) : Nat :=
  Nat.land (Nat.add l (Nat.div (lim N) (nat_lit 15)))
    (Nat.mul (nat_lit 8) (Nat.div (lim N) (nat_lit 15)))

/-- For one of the listed masks no component in the mask is positive. -/
def zeroSec (zs : List Nat) (s : Nat) : Bool :=
  List.rec false (fun z _ ih => cif Nat.beq (Nat.land z s) (nat_lit 0) then true else ih) zs

/-- The index vector packed as `l` belongs to a sector which vanishes. -/
def isZero (N : Nat) (zs : List Nat) (l : Nat) : Bool := force (sector N l) (zeroSec zs)

/-- The entries of a column: the rows `keys i` have a term with the label `l`, whose coefficient is
the listed one, and the row numbers decrease from below `b`. -/
def linkEnts (N : Nat) (ts : List Term) (keys cs : Nat → Nat) (l n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih b e => force (eId e) fun i => cif Nat.blt i b then
      cif (force (Nat.sub (Nat.add (keys i) (lim N)) l) fun d =>
        Option.rec (motive := fun _ => Bool) false
          (fun t => Nat.beq (t.codeAt N (keys i)) (force (eCode e) cs)) (findT N ts d))
      then ih i (eNext e) else false else false) n

/-- The link of a column: its label is in range and does not vanish, and its entries are right. The
rows are those below `R`. -/
def linkCol (N : Nat) (ts : List Term) (zs : List Nat) (keys cs : Nat → Nat) (R a : Nat) : Bool :=
  force (cLab a) fun l => cif Nat.blt l (lim N) then cif isZero N zs l then false else
    linkEnts N ts keys cs l (cLen a) R (cEnt a) else false

/-- The terms of the relation `o`. -/
def sel (ts : List Term) (o : Nat) : List Term :=
  List.rec [] (fun t _ ih => cif Nat.beq t.op o then t :: ih else ih) ts

/-- The term `t` of the row `k` does not vanish. -/
def keeps (N : Nat) (zs : List Nat) (k : Nat) (t : Term) : Bool :=
  cif isZero N zs (Nat.sub (Nat.add k (lim N)) (t.delta N)) then false else
    cif Nat.beq (t.codeAt N k) zeroCode then false else true

/-- The number of terms of the row `k` which do not vanish. -/
def kept (N : Nat) (ts : List Term) (zs : List Nat) (k : Nat) : Nat :=
  List.rec (nat_lit 0) (fun t _ ih => cif keeps N zs k t then Nat.succ ih else ih)
    (force (Nat.shiftRight k (Nat.mul (nat_lit 4) N)) (sel ts))

/-- The first `N` digits of `k` lie between `m` and `14 - m`. -/
def inner (m N k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih k => force (Nat.mod k (nat_lit 16)) fun d =>
      cif Nat.ble m d then cif Nat.ble (Nat.add d m) (nat_lit 14) then
        force (Nat.shiftRight k (nat_lit 4)) ih else false else false) N k

/-- The two relations of number 0 and 1, which are not relations: the row of number 0 at the index
vector `n` is `I(n)`, and the row of number 1 is `-I(n)`. They carry the two sides of the result. -/
def units (N : Nat) : List Term :=
  [⟨0, List.replicate N 0, [(0, N, 1)]⟩, ⟨1, List.replicate N 0, [(0, N, -1)]⟩]

/-- The list has length `N` and entries of absolute value at most `m`. -/
def shOk (m N : Nat) (sh : List Int) : Bool :=
  Bool.and (Nat.beq (List.rec (nat_lit 0) (fun _ _ n => Nat.succ n) sh) N)
    (List.rec true (fun s _ ih => Bool.and (Nat.ble (Int.natAbs s) m) ih) sh)

/-- The check of a term: the shift has length `N` and entries of absolute value at most `m`, and
the coefficient is small. -/
def Term.ok (m N : Nat) (t : Term) : Bool :=
  Bool.and (shOk m N t.sh)
    (Bool.and (List.rec true (fun u _ ih => Bool.and (Nat.blt u.1 (nat_lit 4)) ih) t.lin)
      (Nat.ble (List.rec (nat_lit 0) (fun u _ n =>
        Nat.add (Nat.mul (nat_lit 9) (Int.natAbs u.2.2)) n) t.lin) (nat_lit 32000)))

/-- The check of the templates: the terms are admissible and their numbers `delta` differ. -/
def termsOk (m N : Nat) (ts : List Term) : Bool :=
  List.rec true (fun t ts ih => Bool.and (t.ok m N)
    (Bool.and (Option.rec true (fun _ => false) (findT N ts (t.delta N))) ih)) ts

/-- The relations have numbers from 2 on. -/
def opsOk (ts : List Term) : Bool :=
  List.rec true (fun t _ ih => Bool.and (Nat.ble (nat_lit 2) t.op) ih) ts

/-! ### The two sides of the result -/

/-- A polynomial in three variables: a list of monomials `(i, j, k, c)`, meaning
`c x₀^i x₁^j x₂^k`. -/
abbrev Poly3 := List (Nat × Nat × Nat × Int)

/-- The value at the point `(2^a, 2^b, 2^c)`. -/
def Poly3.at2 (a b c : Nat) (p : Poly3) : Int :=
  List.rec (Int.ofNat (nat_lit 0)) (fun u _ ih => Int.add (Int.mul u.2.2.2
    (Int.ofNat (Nat.shiftLeft (nat_lit 1)
      (Nat.add (Nat.add (Nat.mul a u.1) (Nat.mul b u.2.1)) (Nat.mul c u.2.2.1))))) ih) p

/-- The sum of the absolute values of the coefficients. -/
def Poly3.norm (p : Poly3) : Nat :=
  List.rec (nat_lit 0) (fun u _ ih => Nat.add (Int.natAbs u.2.2.2) ih) p

/-- The exponents are at most `a`, `b`, `c`. -/
def Poly3.degLe (a b c : Nat) (p : Poly3) : Bool :=
  List.rec true (fun u _ ih => Bool.and (Bool.and (Nat.ble u.1 a)
    (Bool.and (Nat.ble u.2.1 b) (Nat.ble u.2.2.1 c))) ih) p

/-- The integer vanishes. -/
def izero (a : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => Nat.beq n (nat_lit 0)) (fun _ => false) a

/-- The polynomial read off from `g` is the product `q p`. Here `v` is the value of `q` at the large
point, `n` its norm, and `a, b, c` bound its exponents. -/
def prodOk (P : Box) (v : Int) (n a b c : Nat) (p : Poly3) (g : Nat) : Bool :=
  Bool.and (Bool.and (Nat.blt a P.D) (Bool.and (Nat.blt b P.E) (Nat.blt c P.F))) <|
  Bool.and (Poly3.degLe (Nat.sub (Nat.pred P.D) a) (Nat.sub (Nat.pred P.E) b)
      (Nat.sub (Nat.pred P.F) c) p)
    (Bool.and (Nat.blt (Nat.mul (nat_lit 4) (Nat.mul n (Poly3.norm p)))
        (Nat.shiftLeft (nat_lit 1) P.W))
      (izero (Int.sub (Int.ofNat (P.cfg.norm g))
        (Int.add (Int.mul v (p.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E))) (Int.ofNat P.cfg.M)))))

/-- The rows from `i` on belong to the relation `o` (0 or 1) and the listed index vectors, and
their multipliers are `q` times the listed polynomials. -/
def sideOk (P : Box) (N o : Nat) (keys v : Nat → Nat) (q : Int) (n a b c : Nat)
    (l : List (List Int × Poly3)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun u _ ih i =>
    Bool.and (Bool.and (Bool.and (shOk (nat_lit 6) N u.1)
        (Nat.beq (keys i) (Nat.add (Nat.mul o (lim N)) (shPack u.1))))
      (prodOk P q n a b c u.2 (v i))) (ih (Nat.succ i))) l

/-- The rows from `i` on belong to the relation `o` (0 or 1) and the listed index vectors. -/
def unitOk (N o : Nat) (keys : Nat → Nat) (l : List (List Int)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun u _ ih i =>
    Bool.and (Bool.and (shOk (nat_lit 6) N u)
      (Nat.beq (keys i) (Nat.add (Nat.mul o (lim N)) (shPack u)))) (ih (Nat.succ i))) l

/-- The number with the digits `l` in base `2^k`, the lowest first. A long literal is written this
way, since the time to read a decimal literal grows with the square of its length. -/
def glue (k : Nat) (l : List Nat) : Nat :=
  List.rec (nat_lit 0) (fun a _ r => Nat.add a (Nat.shiftLeft r k)) l

/-- The rows from `i` on belong to the relation `o` (0 or 1) and the listed index vectors, and
their multipliers are the listed numbers. -/
def packOk (N o : Nat) (keys v : Nat → Nat) (l : List (List Int × Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun u _ ih i =>
    Bool.and (Bool.and (Bool.and (shOk (nat_lit 6) N u.1)
        (Nat.beq (keys i) (Nat.add (Nat.mul o (lim N)) (shPack u.1))))
      (Nat.beq (v i) u.2)) (ih (Nat.succ i))) l

/-- The `r` rows from `i` on belong to relations, with numbers from 2 on. -/
def relRows (N : Nat) (keys : Nat → Nat) (i r : Nat) : Bool :=
  Nat.rec true (fun j ih => bif Nat.ble (Nat.mul (nat_lit 2) (lim N)) (keys (Nat.add i j))
    then ih else false) r

/-- The conditions which are checked before the pass over the columns: the widths, the templates,
the affine forms, the rows and the exponents of `q` are admissible. Here `T` and `M` are the numbers
of terms of the target and of masters, and `R` is the number of rows. -/
def smallOk (P : Box) (m N : Nat) (rels : List Term) (codes rows : Tree) (q : Poly3)
    (a b c T M R : Nat) : Bool :=
  P.ok && Nat.ble m 6 && termsOk m N (units N ++ rels) && opsOk rels && codes.all codeOk &&
    rows.all (inner m N) && rows.wf && Nat.beq (rows.sum fun _ => 1) R && Nat.ble (T + M) R &&
    q.degLe a b c && relRows N (rows.get fun k => k) (T + M) (R - (T + M))

/-! ### The pass over the columns

The multipliers are kept in a tree of literals, the environment. The columns come in layers. Each
column of a layer has one new multiplier, its first entry, and otherwise only multipliers which are
in the environment. The new multiplier is found by division, the column is checked, and the
multiplier is stored. So every entry of the matrix is visited once.

The kernel looks up expressions in its caches by a hash value, and the hash value of a literal
depends only on its lowest 64 bits. The multipliers often agree there. So a multiplier `v` is stored
as `2^64 v + t` with a number `t` which depends on its column (`tag`). Without this the caches are
useless and the check of a large certificate takes ten times as long. -/

/-- The number under which the multiplier `v` is stored. -/
def tag (w v : Nat) : Nat :=
  Nat.add (Nat.shiftLeft v (nat_lit 64)) (Nat.mod w (nat_lit 2305843009213693951))

/-- The residue with the index `i` in the environment. -/
def look (e : Tree) (i : Nat) : Nat := Nat.shiftRight (e.get (fun w => w) i) (nat_lit 64)

/-- A boxed number. The kernel evaluates a look-up of a boxed number only to the box, so that the
same expression for the number is found again. -/
inductive Bx where
  /-- The box. -/
  | mk (n : Nat)

/-- One product, for the table `T` of affine forms and the environment `t`. The function is applied
to the entry of the tree, so the kernel finds the product in its cache if the same multiplier occurs
with the same form in another column, also after the environment has grown. -/
def termE (T : Nat → Fn) (t : Tree) (e : Nat) : Nat :=
  force (eCode e) fun a => Fn.rec (motive := fun _ => Nat) (fun f => force (eId e) fun i =>
    Bx.rec (motive := fun _ => Nat) (fun w => f (Nat.shiftRight w (nat_lit 64))) (t.get Bx.mk i))
    (T a)

/-- The sum over `n` entries, for the environment `t`. -/
def dotE (T : Nat → Fn) (t : Tree) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => nat_lit 0)
    (fun _ ih e => Nat.add (termE T t e) (ih (eNext e))) n

/-- The numbers `f w` for the entries `w` of a tree, normalized and stored, are passed on. -/
def mapF (c : Cfg) (f : Nat → Nat) (t : Tree) : (Tree → Bool) → Bool :=
  Tree.rec (motive := fun _ => (Tree → Bool) → Bool)
    (fun w k => force (tag w (c.norm (f w))) fun v => k (.leaf v))
    (fun m _ _ l r k => l fun a => r fun b => k (.node m a b)) t

/-- The product with the affine form of number `a`. -/
def mulF (T : Nat → Fn) (a v : Nat) : Nat := Fn.rec (motive := fun _ => Nat) (fun f => f v) (T a)

/-- The sum over the entries of a column after the first one. -/
def tailSum (c : Cfg) (T : Nat → Fn) (e : Tree) (w : Nat) : Nat :=
  Nat.mod (dotE T e (Nat.pred (cLen w)) (eNext (cEnt w))) c.M

/-- The new multiplier of a column, by division, up to a multiple of the modulus. Nothing is proved
about it. The coefficients 1 and -1 are treated first, since they need no division. -/
def newVal (c : Cfg) (P Q : Nat → Nat) (T : Nat → Fn) (e : Tree) (w : Nat) : Nat :=
  force (eCode (cEnt w)) fun a =>
    cif Nat.beq (Q a) (nat_lit 1) then Nat.add c.bias (tailSum c T e w)
    else cif Nat.beq (P a) (nat_lit 1) then Nat.sub (Nat.add c.bias c.M) (tailSum c T e w)
    else cif Nat.beq (P a) (nat_lit 0) then
      Nat.div (Nat.mod (Nat.add (Nat.mul (Q a) c.bias) (tailSum c T e w)) c.M) (Q a)
    else Nat.div (Nat.mod (Nat.add (Nat.mul (P a) c.bias)
      (Nat.sub c.M (tailSum c T e w))) c.M) (P a)

/-- The check of a column with the stored new multiplier `v`: the column has an entry, the first one
has the row number `i`, the second one a row number below `n`, and the products cancel. -/
def newOk (c : Cfg) (T : Nat → Fn) (e : Tree) (n i w v : Nat) : Bool :=
  cif Nat.beq (eId (cEnt w)) i then
    cif Nat.ble (nat_lit 1) (cLen w) then
      cif Nat.ble (cLen w) (nat_lit 1) then
        Nat.beq (Nat.mod (Nat.add (force (eCode (cEnt w)) fun a =>
          mulF T a (Nat.shiftRight v (nat_lit 64))) (tailSum c T e w)) c.M) (nat_lit 0)
      else cif Nat.blt (eId (eNext (cEnt w))) n then
        Nat.beq (Nat.mod (Nat.add (force (eCode (cEnt w)) fun a =>
          mulF T a (Nat.shiftRight v (nat_lit 64))) (tailSum c T e w)) c.M) (nat_lit 0)
      else false
    else false
  else false

/-- The pass over a layer with the first row number `i`. The new multipliers are passed on. -/
def mapS (c : Cfg) (P Q : Nat → Nat) (T : Nat → Fn) (e : Tree) (n : Nat) (t : Tree) :
    Nat → (Tree → Bool) → Bool :=
  Tree.rec (motive := fun _ => Nat → (Tree → Bool) → Bool)
    (fun w i k => force (tag w (c.norm (newVal c P Q T e w))) fun v =>
      cif newOk c T e n i w v then k (.leaf v) else false)
    (fun m _ _ l r i k => l i fun a => r (Nat.add i m) fun b => k (.node m a b)) t

/-- A stack of trees with their sizes. The entries of the last tree come first. -/
inductive Stk where
  /-- The empty stack. -/
  | nil
  /-- The tree `t` with `n` entries on top of `s`. -/
  | cons (n : Nat) (t : Tree) (s : Stk)

/-- The tree `t` is put on the stack and merged with the `k` trees on top. The stack is passed
on. -/
def carry (k n : Nat) (t : Tree) (s : Stk) (g : Stk → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Tree → Stk → Bool) (fun n t s => g (.cons n t s))
    (fun _ ih n t s => Stk.rec (motive := fun _ => Bool) false
      (fun m u s _ => force (Nat.add m n) fun q => ih q (.node m u t) s) s) k n t s

/-- The environment of a stack is passed on. -/
def env (s : Stk) (g : Tree → Bool) : Bool :=
  Stk.rec (motive := fun _ => Bool) false (fun _ t s _ =>
    Stk.rec (motive := fun _ => Tree → Bool) g (fun m u _ ih t => ih (.node m u t)) s t) s

/-- A layer of columns: the number of merges after it, the number of columns, and the columns. -/
abbrev Layers := List (Nat × Nat × Tree)

/-- The pass over the layers with `n` multipliers known, followed by the check `fin`. -/
def run (c : Cfg) (P Q : Nat → Nat) (T : Nat → Fn) (fin : Nat → Tree → Bool) (ls : Layers) :
    Nat → Stk → Bool :=
  List.rec (motive := fun _ => Nat → Stk → Bool) (fun n s => env s (fin n))
    (fun l _ ih n s => env s fun e => mapS c P Q T e n l.2.2 n fun t =>
      carry l.1 l.2.1 t s (force (Nat.add n l.2.1) ih)) ls

/-- The columns without a new multiplier. -/
def restOk (c : Cfg) (T : Nat → Fn) (e t : Tree) : Bool :=
  t.all fun a => Nat.beq (Nat.mod (dotE T e (cLen a) (cEnt a)) c.M) (nat_lit 0)

/-- All columns: those of the layers and the others. -/
def colsOf (ls : Layers) (rest : Tree) : Tree :=
  List.rec rest (fun l _ ih => .node l.2.1 l.2.2 ih) ls

/-- The layers have the listed sizes. -/
def layersOk (ls : Layers) : Bool :=
  List.rec true (fun l _ ih => Bool.and (Bool.and l.2.2.wf
    (Nat.beq (l.2.2.sum fun _ => nat_lit 1) l.2.1)) ih) ls

/-- The arithmetic check of a certificate with the affine forms `codes` and `R` rows, with the
constants `c`. The numbers `f w`, for the entries `w` of `an`, are the first multipliers. The check
`side` is about the two sides of the result and gets the bank of all multipliers. -/
def arithOkC (c : Cfg) (codes : Tree) (f : Nat → Nat) (an : Tree) (ls : Layers) (rest : Tree)
    (R : Nat) (side : (Nat → Nat) → Bool) : Bool :=
  Bool.and (Bool.and an.wf (layersOk ls)) <| mapF c f an fun b =>
    run c (codes.get fun a => Nat.sub (c.pos a) (c.neg a))
      (codes.get fun a => Nat.sub (c.neg a) (c.pos a)) (codes.get c.fn)
      (fun n e => cif Nat.beq n R then cif restOk c (codes.get c.fn) e rest then
        side (fun i => Nat.sub (look e i) c.comp) else false else false)
      ls (an.sum fun _ => nat_lit 1) (.cons (an.sum fun _ => nat_lit 1) b .nil)

/-- The arithmetic check `arithOkC` with the constants of a box. -/
def arithOk (P : Box) (codes : Tree) (f : Nat → Nat) (an : Tree) (ls : Layers) (rest : Tree)
    (R : Nat) (side : (Nat → Nat) → Bool) : Bool := arithOkC P.cfg codes f an ls rest R side

/-! ### Arithmetic modulo a power of the second variable

For a family with two variables `x`, `y` the powers of `y` from `y^E` on are dropped: the modulus is
`2^(W (D+1) E)`, the value of `y^E` at the large point. The numbers are shorter, and an accepted
column vanishes modulo `y^E`. -/

/-- The constants of the box `P` for the arithmetic modulo `y^E`. -/
def Box.cut (P : Box) : Cfg where
  mask := P.cfg.mask
  bias := P.cfg.bias
  M := Nat.shiftLeft (nat_lit 1) (Nat.mul (str1 P.W P.D) P.E)
  M2 := Nat.mul (nat_lit 2) (Nat.shiftLeft (nat_lit 1) (Nat.mul (str1 P.W P.D) P.E))
  comp := Nat.sub (Nat.shiftLeft (nat_lit 1) (Nat.mul (str1 P.W P.D) P.E)) P.cfg.bias
  x0 := P.cfg.x0
  x1 := P.cfg.x1
  x2 := P.cfg.x2

/-- The affine form does not contain the third variable. -/
def noThird (a : Nat) : Bool := Nat.beq (dig a (nat_lit 48)) (nat_lit 32768)

/-- The polynomial read off from `g` is the product `q p` without the powers of `y` from `y^E` on.
Here `v` is the value of `q` at the large point, `n` its norm, and `a` bounds its degree in `x`. -/
def cutOk (P : Box) (v : Int) (n a : Nat) (p : Poly3) (g : Nat) : Bool :=
  Bool.and (Nat.blt a P.D) <|
  Bool.and (Poly3.degLe (Nat.sub (Nat.pred P.D) a) (nat_lit 255) (nat_lit 0) p) <|
  Bool.and (Nat.blt (Nat.mul (nat_lit 4) (Nat.mul n (Poly3.norm p)))
      (Nat.shiftLeft (nat_lit 1) P.W))
    (Nat.beq (Nat.mod (Int.natAbs (Int.sub (Int.ofNat (P.cut.norm g))
      (Int.mul v (p.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E))))) P.cut.M) (nat_lit 0))

/-- The rows from `i` on belong to the relation `o` (0 or 1) and the listed index vectors, and their
multipliers are `q` times the listed polynomials, without the powers of `y` from `y^E` on. -/
def sideCut (P : Box) (N o : Nat) (keys v : Nat → Nat) (q : Int) (n a : Nat)
    (l : List (List Int × Poly3)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun u _ ih i =>
    Bool.and (Bool.and (Bool.and (shOk (nat_lit 6) N u.1)
        (Nat.beq (keys i) (Nat.add (Nat.mul o (lim N)) (shPack u.1))))
      (cutOk P q n a u.2 (v i))) (ih (Nat.succ i))) l

/-- The conditions which are checked before the pass, for the arithmetic modulo `y^E`. -/
def smallCut (P : Box) (m N : Nat) (rels : List Term) (codes rows : Tree) (q : Poly3)
    (a T M R : Nat) : Bool :=
  smallOk P m N rels codes rows q a (nat_lit 255) (nat_lit 0) T M R &&
    (codes.all noThird && (Nat.ble (nat_lit 1) P.E && Nat.beq P.F (nat_lit 1)))

/-- The integer with the word `c`, which is `2^31` for zero. -/
def intOf (c : Nat) : Int :=
  cif Nat.ble (nat_lit 2147483648) c
    then force (Nat.sub c (nat_lit 2147483648)) Int.ofNat
    else force (Nat.sub (nat_lit 2147483647) c) Int.negSucc

/-- A polynomial in two variables from a word: for every monomial 8 bits for each exponent and 32
bits for the coefficient. The lowest 8 bits of the word are the number of monomials. -/
def polyOf (w : Nat) : Poly3 :=
  Nat.rec (motive := fun _ => Nat → Poly3) (fun _ => [])
    (fun _ ih e => force (Nat.mod e (nat_lit 256)) fun i =>
      force (Nat.mod (Nat.shiftRight e (nat_lit 8)) (nat_lit 256)) fun j =>
      (i, j, nat_lit 0, intOf (Nat.mod (Nat.shiftRight e (nat_lit 16)) (nat_lit 4294967296))) ::
        force (Nat.shiftRight e (nat_lit 48)) ih)
    (Nat.mod w (nat_lit 256)) (Nat.shiftRight w (nat_lit 8))

/-- The first `N` digits of a packed index vector, minus 6. -/
def vecOf (N k : Nat) : List Int :=
  Nat.rec (motive := fun _ => Nat → List Int) (fun _ => []) (fun _ ih k =>
    force (Nat.mod k (nat_lit 16)) (fun d => Int.subNatNat d (nat_lit 6)) ::
      force (Nat.shiftRight k (nat_lit 4)) ih) N k

/-- A list of index vectors with polynomial coefficients from words: the packed index vector in the
lowest `4 N` bits, and then the polynomial (`polyOf`). A long list is written in this way, since
tuples of numerals are slow to elaborate. -/
def sideOf (N : Nat) (l : List Nat) : List (List Int × Poly3) :=
  l.map fun w => (vecOf N w, polyOf (Nat.shiftRight w (Nat.mul (nat_lit 4) N)))

/-! ### Different labels -/

/-- Merge step: inserts `x` (followed by `xs`, merged by `rec`) into an increasing list. -/
def mergeC (x : Nat) (rec : List Nat → List Nat) (xs : List Nat) : List Nat → List Nat :=
  List.rec (x :: xs) fun y ys ih => cif Nat.blt x y then x :: rec (y :: ys) else y :: ih

/-- Merge of two lists. -/
def merge (l : List Nat) : List Nat → List Nat :=
  List.rec (fun m => m) (fun x xs rec => mergeC x rec xs) l

/-- The labels of the columns, merged along the tree. -/
def labels (t : Tree) : List Nat :=
  Tree.rec (motive := fun _ => List Nat) (fun w => force (cLab w) fun l => [l])
    (fun _ _ _ l r => merge l r) t

/-- The list increases strictly from above `b`. The list is long, so this uses `cond`: the kernel
unfolds a definition at the outermost level, where nested recursors would use the stack. -/
def sortedL (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih b => bif Nat.blt b x then ih x else false) l

end

end QED.Algebra.CompactCert
