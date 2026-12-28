/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Init

/-!
# The operations of the trace program for evaluation by the kernel

The program computes traces of gamma matrices and compares them with lists of labels. This file has
the operations on the states and the reading of the lists; `TraceShare` has the lines, the sites and
the loops. Everything is written with recursors and raw numerals, so that the kernel evaluates it
without unfolding instances.

* A state (`El`) is a list of codes with coefficients. The bits `0` to `4` of a code are the five
  basis vectors of a blade, the bits `5`, `6` the gamma matrices of the two open indices. The digits
  at `7` and `10` give, for each index, the vector `i` whose component is a factor, as `i + 1`. The
  bit `13` is the factor `δ` of the two indices.
* A coefficient (`Pol`) is a list of keys and numbers with increasing keys. The key contains the
  exponents of some variables. The number contains the others and depends on the arithmetic.
* The arithmetic is an argument: `ad` is the sum, `sc n c h` the product with
  `(-1) ^ n * c * z ^ h` and `dm n m` the product with `(-1) ^ n * (dim - m)`.
  `adM`, `scM`, `dmM` compute modulo `M` with `z = 2`.
* `evalTab`: the value of a list of labels; `readTab`: for the comparison with a trace.
* `checkFits`: the labels and the coefficients of the lists are in the given bounds.
* `checkSum`: the sum of the traces.
-/

@[expose] public section

namespace QED.FourLoop.TraceKernel

noncomputable section

/-! ### Evaluation in the right order. -/

/-- `t` if `b` is true, else `e`. -/
macro "cif " b:term " then " t:term " else " e:term : term =>
  `(Bool.rec (motive := fun _ => _) $e $t $b)

/-- `f n`; the kernel computes `n` first. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f (nat_lit 0)) (fun k _ => f k) (Nat.add n (nat_lit 1))

/-- `force n (fun k => e)` without an unfolding, for the innermost loops. -/
macro "cforce " k:ident " := " n:term " in " e:term : term =>
  `(Nat.rec (motive := fun _ => _) ((fun $k => $e) (nat_lit 0)) (fun $k _ => $e)
    (Nat.add $n (nat_lit 1)))

/-- The identity; one unfolding brings the kernel back to its loop, so chains do not nest. -/
def step {α : Type} (a : α) : α := a

/-- A polynomial: keys and numbers. -/
inductive Pol | nil | cons (k c : Nat) (t : Pol)

/-- A state: codes and polynomials. -/
inductive El | nil | cons (s : Nat) (p : Pol) (t : El)

/-- A scalar product: terms `(-1) ^ n * c * z ^ h` with the key `k`. -/
inductive Dot | nil | cons (n k c h : Nat) (t : Dot)

/-- A vector: `w` has two bits for each generator, `1` for plus, `2` for minus; `d j` is the scalar
product with the generator `j`. -/
inductive Vec | mk (w : Nat) (d : Nat → Dot)

/-- `f p`; the kernel computes the list `p` first. The keys and numbers are numerals already, since
every operation forces them. -/
def forceP {α : Type} (p : Pol) : (Pol → α) → α :=
  Pol.rec (motive := fun _ => (Pol → α) → α) (fun f => f .nil)
    (fun k c _ ih f => step (ih fun t => f (.cons k c t))) p

/-- `f e`; the kernel computes `e` first. -/
def forceE {α : Type} (e : El) : (El → α) → α :=
  El.rec (motive := fun _ => (El → α) → α) (fun f => f .nil)
    (fun s p _ ih f => force s fun s => forceP p fun p => ih fun t => f (.cons s p t)) e

/-! ### The two arithmetics. -/

/-- The sum modulo `M`. -/
def adM (M x y : Nat) : Nat := Nat.mod (Nat.add x y) M

/-- The product with `(-1) ^ n * c * 2 ^ h` modulo `M`, for arguments below `M`, handed to `f`. -/
def scM (M n c h : Nat) (f : (Nat → Nat) → Pol) : Pol :=
  let u : (Nat → Nat) → Pol := fun g =>
    cif Nat.beq n (nat_lit 0) then f g else f fun x => g (Nat.sub M x)
  cif Nat.beq h (nat_lit 0) then
    (cif Nat.beq c (nat_lit 1) then
      (cif Nat.beq n (nat_lit 0) then f (fun x => x) else f fun x => Nat.mod (Nat.sub M x) M)
      else u fun x => Nat.mod (Nat.mul x c) M)
  else (cif Nat.beq c (nat_lit 1) then u fun x => Nat.mod (Nat.shiftLeft x h) M
    else u fun x => Nat.mod (Nat.shiftLeft (Nat.mul x c) h) M)

/-- The product with `(-1) ^ n * (2 ^ h - m)` modulo `M`. -/
def dmM (M h n m x : Nat) : Nat :=
  force (cif Nat.beq n (nat_lit 0) then x else Nat.sub M x) fun x =>
    Nat.mod (Nat.add (Nat.shiftLeft x h) (Nat.mul m (Nat.sub M x))) M

/-! ### Polynomials. -/

variable (ad : Nat → Nat → Nat) (sc : Nat → Nat → Nat → ((Nat → Nat) → Pol) → Pol)
  (dm : Nat → Nat → Nat → Nat)

/-- The sum. -/
def merge (p : Pol) : Pol → Pol :=
  Pol.rec (motive := fun _ => Pol → Pol) (fun q => q)
    (fun k c t ih q => Pol.rec (motive := fun _ => Pol) (.cons k c t)
      (fun k' c' t' ih' => cif Nat.ble k' k then cif Nat.beq k k' then cforce s := ad c c' in
          cif Nat.beq s (nat_lit 0) then step (ih t') else .cons k s (ih t')
        else .cons k' c' ih' else .cons k c (ih (.cons k' c' t'))) q) p

/-- The product with the term `(-1) ^ n * c * z ^ h` with the key `s`. -/
def smul (n s c h : Nat) (p : Pol) : Pol :=
  let g : (Nat → Nat) → Pol := fun f => Pol.rec (motive := fun _ => Pol) .nil
    (fun k x _ ih => cforce k := Nat.add k s in cforce x := f x in .cons k x ih) p
  cif Nat.beq n (nat_lit 0) then (cif Nat.beq s (nat_lit 0) then (cif Nat.beq c (nat_lit 1) then
    (cif Nat.beq h (nat_lit 0) then p else sc n c h g) else sc n c h g) else sc n c h g)
    else sc n c h g

/-- The product with `(-1) ^ n * (dim - m)`. -/
def sdim (n m : Nat) (p : Pol) : Pol := Pol.rec (motive := fun _ => Pol) .nil
  (fun k x _ ih => force (dm n m x) fun x => .cons k x ih) p

/-! ### States. -/

/-- The sum of two sorted lists of blades. -/
def mergeE (a : El) : El → El :=
  El.rec (motive := fun _ => El → El) (fun q => q)
    (fun s p t ih q => El.rec (motive := fun _ => El) (.cons s p t)
      (fun s' p' t' ih' => cif Nat.ble s s' then cif Nat.beq s s' then .cons s (merge ad p p')
        (ih t')
        else .cons s p (ih (.cons s' p' t')) else .cons s' p' ih') q) a

/-- The bit `i` of `s`. -/
def bit (s i : Nat) : Nat := Nat.land (Nat.shiftRight s i) (nat_lit 1)

/-- For each `i < 8` and each of the 128 blades the parity of the number of factors from the place
`i` on. -/
def parT : Nat :=
  nat_lit 528294531135665246323700880998041645314428542102808157423953621694093140425847535139867676998363820976548360193130042976197976033968937039895480617766251606186162801417586553913846050226846742932203500204777311328590839129835626287956207978655268641155733329554415643030

/-- The grades of the 128 blades, three bits for each. -/
def grT : Nat :=
  nat_lit 38688605477795291639177638255174619524745213742638081737860757693208305674782301095493395244431646846014899907793992

/-- The seven bits of the blade. -/
def bl (c : Nat) : Nat := Nat.land c (nat_lit 127)

/-- The number of factors of the blade. -/
def grade (c : Nat) : Nat := Nat.land (Nat.shiftRight grT (Nat.mul (nat_lit 3) (bl c))) (nat_lit 7)

/-- The number `2 ^ i`. -/
def two (i : Nat) : Nat := Nat.shiftLeft (nat_lit 1) i

/-- The sign of the generator `i` in a vector. -/
def wt (w i : Nat) : Nat := Nat.land (Nat.shiftRight w (Nat.mul (nat_lit 2) i)) (nat_lit 3)

/-- One operation on the blades whose bit `i` is `v` and whose grade is at most `g`. The code `c`
becomes `c + x - y`. The polynomial goes through `f m`, where `m` is the parity of `n` plus the
number of factors after the place `i`. -/
def opE (i v g n x y : Nat) (f : Nat → Pol → Pol) (a : El) : El :=
  force (Nat.shiftRight parT (Nat.mul (nat_lit 128) (Nat.add i (nat_lit 1)))) fun pt =>
  El.rec (motive := fun _ => El) .nil (fun c p _ ih =>
    cif Nat.beq (bit c i) v then cif Nat.ble (grade c) g then
      force (Nat.sub (Nat.add c x) y) fun s => force (Nat.land (Nat.add n (Nat.shiftRight pt
        (bl c))) (nat_lit 1)) fun m =>
        .cons s (f m p) ih else step ih else step ih) a

/-- The product with `(-1) ^ m`. -/
def one (m : Nat) (p : Pol) : Pol := smul sc m (nat_lit 0) (nat_lit 1) (nat_lit 0) p

/-- The antisymmetric product with the generator `i` from the right. -/
def wedgeA (g n i : Nat) (a : El) : El :=
  cif Nat.beq g (nat_lit 0) then .nil else opE i (nat_lit 0) (Nat.pred g) n (two i) (nat_lit 0)
    (one sc) a

/-- The contraction of the generator `j` with a vector, whose scalar product with it is `d`. -/
def dotA (g n j : Nat) (d : Dot) (a : El) : El := Dot.rec (motive :=
    fun _ => El) .nil (fun _ _ _ _ _ _ =>
  opE j (nat_lit 1) (Nat.succ g) (Nat.succ n) (nat_lit 0) (two j) (fun m p => Dot.rec
    (motive := fun _ => Pol) .nil
    (fun n' k x h _ ih => merge ad (smul sc (Nat.land (Nat.add m n')
      (nat_lit 1)) k x h p) ih) d) a) d

/-- Contraction of the open gamma at the place `j` with the generator `i`: tag `i + 1` at `o`. -/
def openA (g n j i o : Nat) (a : El) : El :=
  opE j (nat_lit 1) (Nat.succ g) (Nat.succ n) (Nat.shiftLeft (Nat.succ i) o) (two j) (one sc) a

/-- The blades with the bit `j`. -/
def hasA (j : Nat) (a : El) : El := El.rec (motive := fun _ => El) .nil (fun c p _ ih =>
  cif Nat.beq (bit c j) (nat_lit 1) then .cons c p ih else step ih) a

/-- The sum of five states. -/
def sum5 (f : Nat → El) : El := mergeE ad (mergeE ad (mergeE ad (f (nat_lit 0)) (f (nat_lit 1)))
  (mergeE ad (f (nat_lit 2)) (f (nat_lit 3)))) (f (nat_lit 4))

/-- `± v` from the right; blades of grade above `g` are dropped. -/
def rmv (g n : Nat) (v : Vec) (a : El) : El := Vec.rec (motive := fun _ => El) (fun w d =>
  let co : (Nat → Nat → El) → El := fun f => sum5 ad fun i => force (wt w i)
    fun x => cif Nat.beq x (nat_lit 0) then .nil else
    f i (Nat.add n (Nat.shiftRight x (nat_lit 1)))
  let op : Nat → Nat → El := fun j o => forceE (hasA j a) fun b => El.rec (motive :=
    fun _ => El) .nil
    (fun _ _ _ _ => co fun i n => openA sc g n j i o b) b
  mergeE ad (mergeE ad (co fun i n => wedgeA sc g n i a) (sum5 ad
    fun j => dotA ad sc g n j (d j) a))
    (mergeE ad (op (nat_lit 5) (nat_lit 7)) (op (nat_lit 6) (nat_lit 10)))) v

/-- `γ_q` with an open index from the right. -/
def rgam (g q : Nat) (a : El) : El := force (Nat.add (nat_lit 5) q) fun j =>
  force (Nat.add (nat_lit 7) (Nat.mul (nat_lit 3) q)) fun o =>
  mergeE ad (mergeE ad (wedgeA sc g (nat_lit 0) j a) (sum5 ad
    fun i => openA sc g (nat_lit 0) i i o a))
    (mergeE ad (opE (nat_lit 5) (nat_lit 1) (Nat.succ g) (nat_lit 1) (nat_lit 8192) (nat_lit 32)
      (one sc) a)
      (opE (nat_lit 6) (nat_lit 1) (Nat.succ g) (nat_lit 1) (nat_lit 8192) (nat_lit 64)
        (one sc) a))

variable (basis : Nat → Vec)

/-- The blades with the value `i` of the open index at `o` (0: none), the tag removed. -/
def tagA (o i : Nat) (a : El) : El := force (Nat.shiftLeft i o) fun y => El.rec (motive :=
    fun _ => El) .nil (fun c p _ ih =>
  cif Nat.beq (Nat.land (Nat.shiftRight c o) (nat_lit 7)) i then force (Nat.sub c y)
    fun s => .cons s p ih else step ih) a

/-- `γ_q` from the right and the sum over the index `q`, which is open. -/
def rclose (g q : Nat) (a : El) : El := force (Nat.add (nat_lit 7) (Nat.mul (nat_lit 3) q))
    fun o =>
  force (Nat.add (nat_lit 5) q) fun j =>
  forceE (tagA o (nat_lit 0) a) fun b =>
  mergeE ad (sum5 ad fun i => forceE (tagA o (Nat.succ i) a) fun b => El.rec (motive :=
    fun _ => El) .nil
      (fun _ _ _ _ => rmv ad sc g (nat_lit 0) (basis i) b) b)
    (mergeE ad (forceE (hasA (nat_lit 13) b) fun b => El.rec (motive :=
      fun _ => El) .nil (fun _ _ _ _ =>
        rgam ad sc g (Nat.sub (nat_lit 1) q) (El.rec (motive :=
          fun _ => El) .nil (fun c p _ ih => .cons (Nat.sub c (nat_lit 8192)) p ih) b)) b)
      (force (Nat.shiftRight parT (Nat.mul (nat_lit 128) (Nat.add j (nat_lit 1)))) fun pt =>
        El.rec (motive := fun _ => El) .nil (fun c p _ ih => cif Nat.beq (bit c (nat_lit 13))
          (nat_lit 1) then step ih else
          force (Nat.sub (grade c) (nat_lit 1)) fun m => cif Nat.ble m g then force (Nat.sub c
            (two j)) fun s =>
            force (Nat.land (Nat.add (nat_lit 1) (Nat.shiftRight pt (bl c))) (nat_lit 1)) fun n =>
            .cons s (sdim dm n m p) ih else step ih) b))

/-- The sum of `γ_ν a γ_ν` over `ν`. -/
def sig (a : El) : El := El.rec (motive := fun _ => El) .nil (fun c p _ ih =>
  force (grade c) fun m =>
    .cons c (sdim dm (Nat.land (Nat.add m (nat_lit 1)) (nat_lit 1)) (Nat.mul
      (nat_lit 2) m) p) ih) a

/-- The blades of grade at most `g`. -/
def cutG (g : Nat) (a : El) : El := El.rec (motive := fun _ => El) .nil (fun c p _ ih =>
  cif Nat.ble (grade c) g then .cons c p ih else step ih) a

/-- `f` of the coefficient of the code `0`; false if there is another code. -/
def last (a : El) (f : Pol → Bool) : Bool := El.rec (motive := fun _ => Bool) (f .nil)
  (fun c p t _ => cif Nat.beq c (nat_lit 0) then
    El.rec (motive := fun _ => Bool) (f p) (fun _ _ _ _ => false) t else false) a

/-- The product with a sum of terms. -/
def out (c : Dot) (p : Pol) : Pol := Dot.rec (motive := fun _ => Pol) .nil
  (fun n k c h _ ih => merge ad (smul sc n k c h p) ih) c

/-! ### Lists of labels. -/

/-- A list of labels with coefficients, packed into numbers. A label has the digits `n_a + 6` in
base `16`. A number `x` contains `n` entries, the first one lowest. An entry is a label of `kb`
bits and the coefficients of `d ^ 0, ..., d ^ (s - 1)`, each plus `2 ^ (w - 1)` in `w` bits. -/
inductive Tab | nil | cons (n kb s w x : Nat) (t : Tab)

/-- Several lists, in the order of the groups of sectors. -/
inductive Tabs | nil | cons (t : Tab) (r : Tabs)

/-- The lowest `w` bits. -/
def low (w x : Nat) : Nat := Nat.mod x (Nat.pow (nat_lit 2) w)

/-- The sum of `c_i * b ^ i` for the `s` lowest digits `c_i` of `y`, with `w` bits each. -/
def horner (b w s y : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat)
  (fun _ _ a => a)
  (fun _ ih y p a => force (Nat.add a (Nat.mul (low w y) p)) fun a =>
    force (Nat.shiftRight y w) fun y => force (Nat.mul p b) fun p => ih y p a)
  s y (nat_lit 1) (nat_lit 0)

/-- What is added for the `s` offsets `2 ^ (w - 1)`: `M` minus their value at `b`, modulo `M`. -/
def offset (M b w s : Nat) : Nat := Nat.sub M (Nat.mod (Nat.mul (Nat.pow (nat_lit 2) (Nat.pred w))
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a) (fun _ ih p a =>
    force (Nat.add a p) fun a => force (Nat.mul p b) fun p => ih p a)
      s (nat_lit 1) (nat_lit 0))) M)

/-- The cell `(k, v)` in front of a polynomial, if `v` is not `0`. -/
def flush (k v : Nat) (p : Pol) : Pol :=
  cif Nat.beq v (nat_lit 0) then step p else .cons k v p

/-- **The value of a list of labels** modulo `M` at `d = b`. The label `k` with the coefficient `c`
gives the key `key k` and the number `val k c`. Neighbours with equal keys are added. -/
def evalTab (M b : Nat) (key : Nat → Nat) (val : Nat → Nat → Nat) (t : Tab) : Pol :=
  Tab.rec (motive := fun _ => Nat → Nat → Pol) (fun k0 v0 => flush k0 v0 .nil)
    (fun n kb s w x _ next k0 v0 => force (offset M b w s) fun o =>
      force (Nat.add kb (Nat.mul s w)) fun e =>
      Nat.rec (motive := fun _ => Nat → Nat → Nat → Pol) (fun _ k0 v0 => step (next k0 v0))
        (fun _ ih x k0 v0 => force (low kb x) fun k => force (key k) fun k1 =>
          force (Nat.mod (val k (Nat.add (horner b w s (Nat.shiftRight x kb)) o)) M) fun v =>
          force (Nat.shiftRight x e) fun x =>
          cif Nat.beq k0 k1 then force (Nat.mod (Nat.add v0 v) M) fun v => step (ih x k0 v)
          else flush k0 v0 (ih x k1 v)) n x k0 v0) t (nat_lit 0) (nat_lit 0)

/-- The sum of the eleven lowest digits of a label. The bytes of the sum of the even and the odd
digits are at most `30`, so the remainder modulo `255` is the sum of the bytes. -/
def digSum (k : Nat) : Nat :=
  force (Nat.land k (nat_lit 17592186044415)) fun k =>
    Nat.mod (Nat.add (Nat.land k (nat_lit 1085102592571150095))
      (Nat.land (Nat.shiftRight k (nat_lit 4)) (nat_lit 1085102592571150095))) (nat_lit 255)

/-- How a label is read for the comparison with a trace: `K - (label ∧ mask)` is the key. The
digits `a1`, `a2` are packed with the widths `w1`, `w2`, as `c1 - digit` and `c2 - digit`. The
additional power of two is `A` minus the sum of the digits of the eleven lines. -/
inductive Read | mk (K mask a1 c1 w1 a2 c2 w2 A : Nat)

/-- The digit `a` of a label. -/
def dig (k a : Nat) : Nat := Nat.land (Nat.shiftRight k (Nat.mul (nat_lit 4) a)) (nat_lit 15)

/-- The key of a label. -/
def Read.key (r : Read) (k : Nat) : Nat :=
  Read.rec (motive := fun _ => Nat) (fun K mask _ _ _ _ _ _ _ => Nat.sub K (Nat.land k mask)) r

/-- The place of a label inside a number. -/
def Read.pos (r : Read) (k : Nat) : Nat :=
  Read.rec (motive := fun _ => Nat) (fun _ _ a1 c1 w1 a2 c2 w2 A =>
    Nat.add (Nat.sub A (digSum k))
      (Nat.add (Nat.mul w1 (Nat.sub c1 (dig k a1))) (Nat.mul w2 (Nat.sub c2 (dig k a2))))) r

/-- The value of a list for the comparison with a trace, times `u`, with `d = b`. -/
def readTab (M b u : Nat) (r : Read) : Tab → Pol :=
  evalTab M b r.key fun k c => Nat.mul (Nat.mod (Nat.shiftLeft c (r.pos k)) M) u

/-- Each even digit of `x` is at most the same digit of `y`: no guard bit is lost in `y - x`. -/
def leEven (x y : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add (Nat.land y (nat_lit 1085102592571150095))
    (nat_lit 1157442765409226768)) (Nat.land x (nat_lit 1085102592571150095)))
      (nat_lit 1157442765409226768)) (nat_lit 1157442765409226768)

/-- Each of the sixteen digits of `x` is at most the same digit of `y`. -/
def leDigits (x y : Nat) : Bool := cif leEven x y then
  leEven (Nat.shiftRight x (nat_lit 4)) (Nat.shiftRight y (nat_lit 4)) else false

/-- The power of two in the reading of a label. -/
def Read.two (r : Read) : Nat := Read.rec (motive := fun _ => Nat) (fun _ _ _ _ _ _ _ _ A => A) r

/-- **The check of the lists of a trace**: the digits of each label are between those of `lo` and
`up`, their sum over the lines is at most `A`, the powers of `d` are at most `hd`, and the sum of
the bounds `2 ^ (w - 1 + A - sum)` of the coefficients is less than `b`. -/
def checkFits (r : Read) (lo up hd b : Nat) (l : Tabs) : Bool :=
  Tabs.rec (motive := fun _ => Nat → Bool) (fun a => Nat.blt a b) (fun t _ next a =>
    Tab.rec (motive := fun _ => Nat → Bool) (fun a => step (next a)) (fun n kb s w x _ ih a =>
      force (Nat.add kb (Nat.mul s w)) fun e =>
      cif Nat.ble s (Nat.succ hd) then
        Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ a => step (ih a)) (fun _ ih x a =>
          force (low kb x) fun k => force (digSum k) fun q =>
          cif leDigits lo k then cif leDigits k up then cif Nat.ble q r.two then
            force (Nat.add a (Nat.pow (nat_lit 2)
              (Nat.add (Nat.pred w) (Nat.sub r.two q)))) fun a =>
            force (Nat.shiftRight x e) fun x => ih x a
          else false else false else false) n x a
      else false) t a) l (nat_lit 0)

/-- A bound for the sum of the absolute values of the coefficients of `(d - 4) ^ i` in the lists,
for labels with `kb` bits and less than `m` powers. With `g = 5` the coefficients are those of the
powers of `d`, with `g = 1` those of the powers of `d - 4`. The result is at least `2 ^ 64` if a
list has other sizes. -/
def weight (g kb0 m : Nat) (l : Tabs) : Nat :=
  Tabs.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun t _ next a =>
    Tab.rec (motive := fun _ => Nat → Nat) (fun a => step (next a)) (fun n kb s w _ _ ih a =>
      cif Nat.beq kb kb0 then cif Nat.ble s m then
        force (Nat.add a (Nat.mul (Nat.mul n s) (Nat.mul (Nat.pow (nat_lit 2) (Nat.pred w))
          (Nat.pow g (Nat.pred s))))) ih
      else nat_lit 18446744073709551616 else nat_lit 18446744073709551616) t a) l (nat_lit 0)

/-- `f` of the sum of the values of `2 ^ n` lists and of the lists that are left. -/
def sumTabs (g : Tab → Pol) (ad : Nat → Nat → Nat) (n : Nat) :
    Tabs → (Pol → Tabs → Bool) → Bool :=
  Nat.rec (motive := fun _ => Tabs → (Pol → Tabs → Bool) → Bool)
    (fun l f => Tabs.rec (motive := fun _ => Bool) (f .nil .nil) (fun t r _ => forceP (g t)
      fun p => f p r) l)
    (fun _ ih l f => ih l fun p l => ih l fun q l => forceP (merge ad p q) fun p => f p l) n

/-- The two polynomials are equal. -/
def same (p : Pol) : Pol → Bool :=
  Pol.rec (motive := fun _ => Pol → Bool) (fun q => Pol.rec true (fun _ _ _ _ => false) q)
    (fun k c _ ih q => Pol.rec false (fun k' c' t' _ =>
      cif Nat.beq k k' then cif Nat.beq c c' then step (ih t') else false else false) q) p

/-- No list is left. -/
def Tabs.none (l : Tabs) : Bool := Tabs.rec true (fun _ _ _ => false) l

/-! ### The sum of the traces. -/

/-- The number that orders the labels: first the digits in `mask`, the largest ones first, then the
digits `a1` and `a2`. This is the order of the keys of the traces. -/
def ord (mask a1 a2 k : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.sub mask (Nat.land k mask)) (nat_lit 8))
    (Nat.add (Nat.shiftLeft (dig k a1) (nat_lit 4)) (dig k a2))

/-- The labels as keys `o k`, with the coefficients at `d = b` times `g k`, modulo `M`. -/
def cells (M b : Nat) (o g : Nat → Nat) : Tab → Pol := evalTab M b o fun k c => Nat.mul c (g k)

/-- The derivative `-M d/dM` at `M = 1` of a list of labels with the additional digit `15 - e` at
the place `15` for the power `M ^ e`. The mass is also in the lines `a`, `b`, `c`. -/
def slope (M z : Nat) (o : Nat → Nat) (a b c : Nat) (t : Tab) : Pol :=
  let r : Nat → Nat := fun k => Nat.land k (nat_lit 1152921504606846975)
  let up : Nat → Pol := fun a => cells M z (fun k => o (Nat.add (r k) (Nat.pow (nat_lit 16) a)))
    (fun k => Nat.sub (Nat.add M (Nat.mul (nat_lit 2) (dig k a))) (nat_lit 12)) t
  merge (adM M) (merge (adM M) (up a) (up b)) (merge (adM M) (up c)
    (cells M z (fun k => o (r k)) (fun k => Nat.sub (Nat.add M (dig k (nat_lit 15)))
      (nat_lit 15)) t))

/-- The numbers of a polynomial times `v`, modulo `M`. -/
def timesP (M v : Nat) (p : Pol) : Pol := Pol.rec (motive := fun _ => Pol) .nil
  (fun k x _ ih => force (Nat.mod (Nat.mul x v) M) fun x => .cons k x ih) p

/-- **The check of the sum**: `(d - 3)` times the sum of the lists `two` plus `(d - 1)` times the
derivative of the sum of the lists `one` is the list `goal`, whose coefficients are polynomials in
`d - 4`. The numbers are computed modulo `M = 2 ^ 361 - 1` at `d = z = 2 ^ 60 + 4`. The sum of the
absolute values of all coefficients is less than `2 ^ 58`. -/
def checkSum (o : Nat → Nat) (a b c n m : Nat) (two one : Tabs) (goal : Tab) : Bool :=
  force (Nat.sub (Nat.pow (nat_lit 2) (nat_lit 361)) (nat_lit 1)) fun M =>
  force (nat_lit 1152921504606846980) fun z =>
  cif Nat.blt (Nat.add (Nat.mul (nat_lit 2) (weight (nat_lit 5) (nat_lit 56) (nat_lit 5) two))
      (Nat.add (Nat.mul (nat_lit 512) (weight (nat_lit 5) (nat_lit 64) (nat_lit 5) one))
        (weight (nat_lit 1) (nat_lit 56) (nat_lit 6) (.cons goal .nil))))
      (nat_lit 288230376151711744) then
  sumTabs (cells M z o fun _ => nat_lit 1) (adM M) n two fun p l => cif l.none then
    sumTabs (slope M z o a b c) (adM M) m one fun q l => cif l.none then
      forceP (merge (adM M) (timesP M (Nat.sub z (nat_lit 3)) p)
        (timesP M (Nat.sub z (nat_lit 1)) q)) fun p =>
          forceP (cells M (Nat.sub z (nat_lit 4)) o (fun _ => nat_lit 1) goal) fun q => same p q
      else false
    else false
  else false

end

end QED.FourLoop.TraceKernel

end
