/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowTable
public import QED.Quadrature.ResidualCode

/-!
# The test of one leg of the row: the program

On one leg the row is given by polynomials in a variable `z` with `|z| ≤ 1`. The test computes the
residual of the row exactly, as polynomials with integer coefficients, and bounds all of them. The
system is stored by columns, `Col`.

A polynomial `u` with integer coefficients is used in the form of one natural number, its wide
number: the coefficient of `z ^ k` plus an offset is the digit with the number `k` in the base
`2 ^ w`. The digits of the offsets form a number `low`, the same for all polynomials of a leg. So
the wide number minus `low` is the value of `u` at `2 ^ w`, and a product of polynomials is one
product of integers. The test needs only the digits of the wide numbers. Therefore nothing has to be
proved about the way in which `withWide` computes them from the stored numbers, which have shorter
digits.

Every number is computed once, before it is used.

* `finTest`: the test of a leg at finite `x`, also if one end is a singular point;
* `farTest`: the test of the last leg, which goes to infinity, in the variable `1 / x`.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open QED.Quadrature.ComplexPanel (bindN bindZ)
open QED.Quadrature.Residual (ones test)

noncomputable section

/-- A binary tree. In `node m l r` the entries of `l` have the numbers below `m`. -/
inductive ITree (α : Type) where
  /-- one entry -/
  | leaf (a : α)
  /-- two trees -/
  | node (m : ℕ) (l r : ITree α)

/-- The entry with the number `i`. -/
def ITree.get {α : Type} (t : ITree α) (i : ℕ) : α :=
  ITree.rec (fun a => a) (fun m _ _ l r => Bool.rec r l (Nat.blt i m)) t

/-- The function `f`, applied to all entries. -/
def ITree.map {α γ : Type} (f : α → γ) (t : ITree α) : ITree γ :=
  ITree.rec (fun a => .leaf (f a)) (fun m _ _ l r => .node m l r) t

/-- The polynomials of one function: exponents, which are needed only on the last leg, the number of
the orders, and the polynomials in some form. -/
structure Fn (α : Type) where
  /-- the exponent of the function -/
  a : ℕ
  /-- the exponent of the multiplier -/
  q : ℕ
  /-- for each order the number of further coefficients of the residual that vanish -/
  k : List ℕ
  /-- the number of the orders -/
  o : ℕ
  /-- the polynomials -/
  u : α

/-- The numbers of a leg. The polynomials are stored in one number for each function: first those
for the power `0` of the logarithm, for all orders, then those for the power `1`, and so on. -/
structure LegData where
  /-- the width of the digits of the products -/
  w : ℕ
  /-- the width of the digits of the wide numbers -/
  v : ℕ
  /-- the number of the coefficients of the polynomials -/
  M : ℕ
  /-- the logarithm of a power of `2` that is at least `M` -/
  T : ℕ
  /-- the number of the coefficients of the residual that need not vanish -/
  n : ℕ
  /-- a bound of the degrees of the coefficients of the system -/
  D : ℕ
  /-- the centre: the variable `x` or `1 / x` is `(C + R z) / Q` -/
  C : ℕ
  /-- the radius -/
  R : ℕ
  /-- the denominator -/
  Q : ℕ
  /-- a common denominator of the exponents of the factors in front of the polynomials -/
  h : ℕ
  /-- the exponent of the first factor, times `h` -/
  s : ℤ
  /-- a bound of the exponents, times `h` -/
  s' : ℕ
  /-- the shape: widths, lengths, and logarithms of powers of `2` that are at least the lengths -/
  σ : List (ℕ × ℕ × ℕ)
  /-- for each power of the logarithm the number of the coefficients of the residual that vanish,
  and the bound of the others, as a power of `2` -/
  es : List (ℕ × ℕ)
  /-- the polynomials -/
  U : ITree (Fn ℕ)

/-! ### Reading the polynomials -/

variable {β : Type}

/-- One piece of the shape: the power of `2` and the number of the bits, the place in the wide
number, and the steps in which the digits are separated. -/
structure Piece where
  /-- the power of `2` -/
  m : ℕ
  /-- the number of the bits -/
  b : ℕ
  /-- the place -/
  p : ℕ
  /-- the steps: a mask and two shifts -/
  l : List (ℕ × ℕ × ℕ)

/-- The steps for digits of the width `a`, beginning with blocks of `2 ^ t` digits, `n` of them. -/
def withSteps (w a t : ℕ) : ℕ → (List (ℕ × ℕ × ℕ) → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (ℕ × ℕ × ℕ) → β) → β) (fun _ f => f [])
    (fun t ih n f => bindN (Nat.mul a (Nat.pow 2 t)) fun x =>
      bindN (Nat.mul w (Nat.pow 2 t)) fun y =>
      bindN (Nat.mul (Nat.pred (Nat.pow 2 x)) (ones (Nat.mul 2 y) n)) fun m =>
        ih (Nat.mul 2 n) fun l => f ((m, x, y) :: l)) t

/-- What is added to one half of the power of `2` in the offset of each stored digit. It is also
written in the files with numbers, so that files with another offset are refused. -/
def offset : ℕ := 1

/-- The pieces of a shape, the first at the place `p`, and the wide number of the offsets, which are
half of the powers of `2`, plus one. (With one half of the powers alone, all numbers with the first
coefficient zero would be equal in the lowest `64` bits, and the kernel is slow with many such
numbers.) -/
def withPieces (w : ℕ) (σ : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → (List Piece → ℕ → β) → β :=
  List.rec (motive := fun _ => ℕ → ℕ → (List Piece → ℕ → β) → β) (fun _ s f => f [] s)
    (fun c _ ih p s f => withSteps w c.1 c.2.2 1 fun l => bindN (Nat.mul c.1 c.2.1) fun b =>
      bindN (Nat.pow 2 b) fun m => bindN (Nat.add s (Nat.shiftLeft
        (Nat.mul (Nat.add (Nat.pow 2 (Nat.pred c.1)) offset) (ones w c.2.1)) p)) fun s =>
      bindN (Nat.add p (Nat.mul w c.2.1)) fun p' => ih p' s fun ps s => f (⟨m, b, p, l⟩ :: ps) s) σ

/-- The digits of `x` with larger distances. -/
def withSpread (l : List (ℕ × ℕ × ℕ)) : ℕ → (ℕ → β) → β :=
  List.rec (motive := fun _ => ℕ → (ℕ → β) → β) (fun x f => f x) (fun c _ ih x f =>
    bindN (Nat.add (Nat.land x c.1) (Nat.shiftLeft (Nat.land (Nat.shiftRight x c.2.1) c.1) c.2.2))
      fun x => ih x f) l

/-- One polynomial from the first bits of `x`, and the rest of `x`. -/
def withPoly (ps : List Piece) : ℕ → ℕ → (ℕ → ℕ → β) → β :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → β) → β) (fun s x f => f s x)
    (fun p _ ih s x f => bindN (Nat.mod x p.m) fun y => withSpread p.l y fun y =>
      bindN (Nat.add s (Nat.shiftLeft y p.p)) fun s => bindN (Nat.shiftRight x p.b) fun x =>
        ih s x f) ps

/-- The polynomials for all orders. -/
def withPolys (ps : List Piece) (o : ℕ) : ℕ → (List ℕ → ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List ℕ → ℕ → β) → β) (fun x f => f [] x)
    (fun _ ih x f => withPoly ps 0 x fun u x => ih x fun l x => f (u :: l) x) o

/-- The polynomials for `T` powers of the logarithm. -/
def withLogs (ps : List Piece) (o T : ℕ) : ℕ → (List (List ℕ) → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (List ℕ) → β) → β) (fun _ f => f [])
    (fun _ ih x f => withPolys ps o x fun l x => ih x fun L => f (l :: L)) T

/-- The wide numbers of all functions. -/
def withWide (ps : List Piece) (T : ℕ) (U : ITree (Fn ℕ)) : (ITree (Fn (List (List ℕ))) → β) → β :=
  ITree.rec (motive := fun _ => (ITree (Fn (List (List ℕ))) → β) → β)
    (fun r f => withLogs ps r.o T r.u fun L => f (.leaf ⟨r.a, r.q, r.k, r.o, L⟩))
    (fun m _ _ l r f => l fun a => r fun b => f (.node m a b)) U

/-! ### The derivatives -/

/-- The number with the digits `g 0, ..., g (n - 1)` in the base `2 ^ w`. -/
def digSum (w : ℕ) (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k s => Nat.add s (Nat.shiftLeft (g k) (Nat.mul w k))) n

/-- The digits `2 ^ w - 1` at all places `k < n` for which the bit `t` of `k` is one. -/
def bitMask (w n t : ℕ) : ℕ := digSum w (fun k =>
  Nat.mul (Nat.mod (Nat.shiftRight k t) 2) (Nat.pred (Nat.pow 2 w))) n

/-- The masks for the bits `t < T`, the highest first. -/
def withMasks (w n T : ℕ) : (List ℕ → β) → β := Nat.rec (motive := fun _ => (List ℕ → β) → β)
  (fun f => f []) (fun t ih f => bindN (bitMask w n t) fun m => ih fun l => f (m :: l)) T

/-- The test `c` at the wide number of `u + X u'`. After the bits `t, t + 1, ...` the number `a` is
the sum of the digits `(k / 2 ^ t + 1) * u_k`. (The digits of `X u'` alone would all begin with a
zero, and the kernel is slow with many numbers that are equal in the lowest `64` bits.) -/
def slopeK (u : ℕ) (ms : List ℕ) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun a c => c a)
    (fun m _ ih a c => bindN (Nat.sub (Nat.add (Nat.mul 2 a) (Nat.land u m)) u) fun a => ih a c) ms

/-- The test of the digits and the numbers of `u + X u'` for the polynomials of all orders. -/
def slopesK (ms : List ℕ) (lim : ℕ) (us : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun c => c []) (fun u _ ih c =>
    and (Nat.beq (Nat.land u lim) u) (slopeK u ms u fun s => ih fun l => c (s :: l))) us

/-- The same for all powers of the logarithm. -/
def logsK (ms : List ℕ) (lim : ℕ) (L : List (List ℕ)) : (List (List ℕ × List ℕ) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (List ℕ × List ℕ) → Bool) → Bool) (fun c => c [])
    (fun us _ ih c => slopesK ms lim us fun ss => ih fun V => c ((us, ss) :: V)) L

/-- The values of the polynomials of one function: for each power of the logarithm the wide numbers
of `u` and of `u + X u'` for all orders. -/
abbrev Vals := Fn (List (List ℕ × List ℕ))

/-- The same for all functions. -/
def treeK (ms : List ℕ) (lim : ℕ) (W : ITree (Fn (List (List ℕ)))) : (ITree Vals → Bool) → Bool :=
  ITree.rec (motive := fun _ => (ITree Vals → Bool) → Bool)
    (fun r c => logsK ms lim r.u fun V => c (.leaf ⟨r.a, r.q, r.k, r.o, V⟩))
    (fun m _ _ l r c => l fun a => r fun b => c (.node m a b)) W

/-! ### Evaluation of the system -/

/-- The value of `f` at the list `g k, ..., g (k + n - 1)`, which is computed first. -/
def withFun (g : ℕ → ℕ) (n : ℕ) : ℕ → (List ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List ℕ → β) → β) (fun _ f => f [])
    (fun _ ih k f => bindN (g k) fun y => ih (Nat.succ k) fun l => f (y :: l)) n

/-- The element with the number `j` of a list, or `d`. -/
def at' {α : Type} (d : α) (l : List α) : ℕ → α :=
  List.rec (fun _ => d) (fun a _ ih j => Nat.rec a (fun p _ => ih p) j) l

/-- The list without its first `k` elements. -/
def dropL {α : Type} (k : ℕ) : List α → List α :=
  Nat.rec (fun l => l) (fun _ ih l => List.rec [] (fun _ l' _ => ih l') l) k

/-- The test `c` at the sum of the products of the coefficients `l` and the numbers `Y`, which must
not be fewer. The sums of the positive and of the negative products start with `p` and `n`. -/
def evK (l : List ℤ) : List ℕ → ℕ → ℕ → (ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → (ℤ → Bool) → Bool)
    (fun _ p n c => bindZ (Int.subNatNat p n) c)
    (fun a _ ih Y p n c => List.rec (motive := fun _ => Bool) false (fun y Y' _ =>
      Int.rec (motive := fun _ => Bool)
        (fun k => bindN (Nat.add p (Nat.mul k y)) fun p => ih Y' p n c)
        (fun k => bindN (Nat.add n (Nat.mul (Nat.succ k) y)) fun n => ih Y' p n c) a) Y) l

/-- The same for a list of polynomials. -/
def evsK (Y : List ℕ) (ls : List (List ℤ)) : (List ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℤ → Bool) → Bool) (fun c => c [])
    (fun l _ ih c => evK l Y 0 0 fun z => ih fun zs => c (z :: zs)) ls

/-- The same for the entries of a column. The list `Y` begins at an element which depends on the
exponents, `d` minus the exponent of the multiplier. Each entry is stored with the values of its
function. -/
def entK (U : ITree Vals) (Y : List ℕ) (d : ℕ) (es : List (ℕ × List (List ℤ))) :
    (List (List (List ℕ × List ℕ) × List ℤ) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (List (List ℕ × List ℕ) × List ℤ) → Bool) → Bool)
    (fun c => c [])
    (fun e _ ih c => Fn.rec (fun _ q _ _ V => and (Nat.ble q d)
      (evsK (dropL (Nat.sub d q) Y) e.2 fun zs => ih fun r => c ((V, zs) :: r))) (U.get e.1)) es

/-! ### One component of the residual -/

/-- The test `c` at sums of products of the values `us` with the factors `zs`: `p` and `n` are the
sums with positive and with negative factors, `s` and `t` the sums of the factors. The last two are
needed because all values have the same offset. -/
def conv (us : List ℕ) : List ℤ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℤ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun _ p n s t c => c p n s t)
    (fun u _ ih zs p n s t c => List.rec (motive := fun _ => Bool) (c p n s t) (fun z zs' _ =>
      Int.rec (motive := fun _ => Bool)
        (fun k => bindN (Nat.add p (Nat.mul u k)) fun p => bindN (Nat.add s k) fun s =>
          ih zs' p n s t c)
        (fun k => bindN (Nat.succ k) fun k => bindN (Nat.add n (Nat.mul u k)) fun n =>
          bindN (Nat.add t k) fun t => ih zs' p n s t c) z) zs) us

/-- The values of the functions for the power `t` of the logarithm. -/
def logOf (t : ℕ) (V : List (List ℕ × List ℕ)) : List ℕ × List ℕ := at' ([], []) V t

/-- The sum over the entries of a column, for the order `b` and the power `t` of the logarithm. -/
def sumK (b t : ℕ) (r : List (List (List ℕ × List ℕ) × List ℤ)) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool)
    (fun p n s t c => c p n s t)
    (fun e _ ih p n s t' c => conv (dropL b (logOf t e.1).1) e.2 p n s t' fun p n s t' =>
      ih p n s t' c) r

/-- The numbers of the test which are the same for all functions of a leg. -/
structure Par where
  /-- the width of the digits of the products -/
  w : ℕ
  /-- the number of the coefficients of the residual which may be different from zero -/
  n : ℕ
  /-- the factor of the exponents -/
  h : ℕ
  /-- the factor of the entries, a positive and a negative part -/
  bp : ℕ
  /-- the negative part -/
  bn : ℕ
  /-- the offset of the values of the polynomials `u` -/
  low : ℕ
  /-- the offset of the values of `u + X u'` -/
  lowS : ℕ
  /-- for each power of the logarithm the number of the coefficients that vanish, and the bound of
  the others, as a power of `2` -/
  es : List (ℕ × ℕ)

/-- The test of one component. The factors `hs`, `gs`, `ls` belong to `u + X u'`, to `u`, and to the
polynomials `u` for the next power of the logarithm. -/
def comp (P : Par) (hs gs ls : List ℤ) (V : List (List ℕ × List ℕ))
    (r : List (List (List ℕ × List ℕ) × List ℤ)) (κ e t b : ℕ) : Bool :=
  conv (dropL b (logOf t V).2) hs 0 0 0 0 fun p₁ n₁ s₁ t₁ =>
  conv (dropL b (logOf t V).1) gs 0 0 0 0 fun p₂ n₂ s₂ t₂ =>
  conv (dropL b (logOf (Nat.succ t) V).1) ls p₂ n₂ s₂ t₂ fun p₂ n₂ s₂ t₂ =>
  sumK b t r 0 0 0 0 fun p₃ n₃ s₃ t₃ =>
  bindN (Nat.add p₃ (Nat.mul P.low t₃)) fun p₃ => bindN (Nat.add n₃ (Nat.mul P.low s₃)) fun n₃ =>
  bindN (Nat.add (Nat.add (Nat.add p₁ (Nat.mul P.lowS t₁)) (Nat.add p₂ (Nat.mul P.low t₂)))
    (Nat.add (Nat.mul P.bp p₃) (Nat.mul P.bn n₃))) fun p =>
  bindN (Nat.add (Nat.add (Nat.add n₁ (Nat.mul P.lowS s₁)) (Nat.add n₂ (Nat.mul P.low s₂)))
    (Nat.add (Nat.mul P.bp n₃) (Nat.mul P.bn p₃))) fun n => test P.w κ P.n e p n

/-- All tests `f b` with `b < n`. -/
def allBelow (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun b ih => and (f b) ih) n

/-- The products of the elements of a list with an integer, computed first. -/
def withScaled (a : ℤ) (l : List ℤ) : (List ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℤ → Bool) → Bool) (fun c => c [])
    (fun z _ ih c => bindZ (Int.mul a z) fun z => ih fun l => c (z :: l)) l

/-- The sums `a * x + b * y` for the elements of two lists. -/
def withComb (a b : ℤ) (l : List ℤ) : List ℤ → (List ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℤ → (List ℤ → Bool) → Bool) (fun _ c => c [])
    (fun x _ ih l' c => List.rec (motive := fun _ => Bool) (c []) (fun y l' _ =>
      bindZ (Int.add (Int.mul a x) (Int.mul b y)) fun z => ih l' fun l => c (z :: l)) l') l

/-- The tests for all powers of the logarithm, the first being `t`, and all orders. -/
def comps (P : Par) (hs gs : List ℤ) (u : Vals)
    (r : List (List (List ℕ × List ℕ) × List ℤ)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun e _ ih t => and
    (withScaled (Int.ofNat (Nat.succ t)) hs fun ls => allBelow (fun b =>
      bindN (Nat.add e.1 (at' 0 u.k b)) fun κ => comp P hs gs ls u.u r κ e.2 t b) u.o)
    (ih (Nat.succ t))) P.es

/-! ### The leg -/

/-- What distinguishes the last leg from the others. -/
structure Kind where
  /-- the factor of the derivative -/
  A : ℕ
  /-- the factor of the derivative of the leading coefficient -/
  B : ℕ
  /-- the coefficients of this derivative -/
  der : ℕ → List ℤ → List ℤ

/-- The sum of the absolute values of the coefficients. -/
def sumAbs (ls : List (List ℤ)) : ℕ := List.rec 0 (fun l _ ih =>
  Nat.add (List.rec 0 (fun c _ ih => Nat.add (Int.natAbs c) ih) l) ih) ls

/-- The test of the column `j`. The numbers `s + h * u.a` are `h` times the exponents of the factors
in front of the polynomials. -/
def column (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ) (U : ITree Vals) (j : ℕ)
    (c : Col) : Bool :=
  Fn.rec (fun a q k o V => bindN (Nat.add D a) fun d =>
    and (and (Nat.ble q (Nat.succ d)) (Nat.ble (Int.natAbs (Int.add s (Int.ofNat (Nat.mul P.h a))))
      s')) (bindN (Nat.sub d q) fun i =>
    evsK (dropL i Y) c.e fun E => evsK (dropL i Y) (c.e.map (T.der (Nat.sub q a))) fun F =>
    withScaled (Int.ofNat (Nat.mul T.A P.h)) E fun hs =>
    withComb (Int.mul (Int.ofNat T.A) (Int.sub (Int.add s (Int.ofNat (Nat.mul P.h a)))
      (Int.ofNat P.h))) (Int.ofNat T.B) E F fun gs =>
    entK U Y (Nat.succ d) c.ent fun r => comps P hs gs ⟨a, q, k, o, V⟩ r 0)) (U.get j)

/-- The tests of all columns. -/
def columns (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ) (U : ITree Vals)
    (S : List Col) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih j => and (column P T D s s' Y U j c) (ih (Nat.succ j))) S

/-- The coefficients `k * l k` for `k ≥ 1`: the coefficients of the derivative. -/
def derL (l : List ℤ) : List ℤ := List.rec [] (fun _ l _ =>
  List.rec (motive := fun _ => ℕ → List ℤ) (fun _ => []) (fun c _ ih k =>
    Int.mul (Int.ofNat k) c :: ih (Nat.succ k)) l 1) l

/-- The coefficients `(g - k) * l k`: those of the derivative of the reversed polynomial. -/
def revL (g : ℕ) (l : List ℤ) : List ℤ :=
  List.rec (motive := fun _ => ℕ → List ℤ) (fun _ => []) (fun c _ ih k =>
    Int.mul (Int.subNatNat g k) c :: ih (Nat.succ k)) l 0

/-- All tests except those of the columns: the widths are large enough. The number `y` bounds the
powers of the variable, `m₁` and `m₂` bound the sums of the coefficients in one column, those of the
leading coefficients and those of the entries. -/
def sizes (L : LegData) (T : Kind) (r y m₁ m₂ : ℕ) : Bool :=
  and (and (Nat.ble (Nat.succ L.v) L.w) (Nat.ble L.M (Nat.pow 2 L.T)))
    (bindN (Nat.mul (Nat.pow 2 L.v) (Nat.mul y (Nat.add (Nat.mul m₁
      (Nat.add (Nat.mul T.A (Nat.add L.s' (Nat.mul L.h (Nat.add L.M L.es.length))))
        (Nat.mul r (Nat.succ L.D)))) (Nat.mul r m₂)))) fun m =>
      List.rec true (fun e _ ih =>
        and (Nat.ble (Nat.add m (Nat.pow 2 (Nat.succ e.2))) (Nat.pow 2 L.w)) ih) L.es)

/-- The test of a leg with the powers `g` of the variable, times powers of the denominator. The
numbers `bp - bn` and `r` are the factors of the entries. -/
def legTest (S : List Col) (L : LegData) (bp bn : ℕ) (T : Kind) (g : ℕ → ℕ) : Bool :=
  bindN bp fun bp => bindN bn fun bn =>
  withPieces L.w L.σ 0 0 fun ps low => withMasks L.w L.M L.T fun ms =>
  bindN (digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M) fun lim =>
  and (Nat.beq (Nat.land low lim) low) (slopeK low ms low fun lowS =>
  withFun g (Nat.succ L.D) 0 fun Y => withWide ps L.es.length L.U fun W => treeK ms lim W fun U =>
    columns ⟨L.w, L.n, L.h, bp, bn, low, lowS, L.es⟩ T L.D L.s L.s' Y U S 0)

/-- **The test of a leg at finite `x`.** -/
def finTest (S : List Col) (L : LegData) (m₁ m₂ : ℕ) : Bool :=
  bindN (Nat.mul L.h L.R) fun r => bindN (Nat.add L.C (Nat.mul L.R (Nat.pow 2 L.w))) fun X =>
  bindN (Nat.mul r (Nat.pow 2 L.w)) fun B =>
  and (sizes L ⟨L.Q, B, fun _ => derL⟩ r (Nat.pow (Nat.max (Nat.add L.C L.R) L.Q) L.D) m₁ m₂)
    (legTest S L B 0 ⟨L.Q, B, fun _ => derL⟩
      fun k => Nat.mul (Nat.pow X k) (Nat.pow L.Q (Nat.sub L.D k)))

/-- **The test of the last leg.** -/
def farTest (S : List Col) (L : LegData) (m₁ m₂ : ℕ) : Bool :=
  bindN (Nat.mul L.R (Nat.pow 2 L.w)) fun X =>
  and (sizes L ⟨1, L.h, revL⟩ L.h (Nat.pow (Nat.max L.R L.Q) L.D) m₁ m₂)
    (legTest S L 0 L.h ⟨1, L.h, revL⟩
      fun k => Nat.mul (Nat.pow X (Nat.sub L.D k)) (Nat.pow L.Q k))

/-- The test of the sums of the absolute values of the coefficients in the columns. -/
def sumTest (S : List Col) (m₁ m₂ : ℕ) : Bool :=
  List.rec true (fun c _ ih => and (and (Nat.ble (sumAbs c.e) m₁)
    (Nat.ble (List.rec 0 (fun p _ ih => Nat.add (sumAbs p.2) ih) c.ent) m₂)) ih) S

end

end QED.FourLoop.Passage.Leg
