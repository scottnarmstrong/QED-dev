/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Std.Data.HashMap
public meta import Std.Data.HashMap

/-!
# Programs for the multipliers of a certificate

A certificate by labels has one row for each relation, with a multiplier. The text of a certificate
has only few of the multipliers. For each other row it names a label, and the multiplier follows
from the condition that the sum of all contributions to this label is zero. The programs of this
file read the text and compute the multipliers. Nothing has to be trusted here: the kernel tests
the finished tables.

**Numbers.** A multiplier is a polynomial of degree at most `13` in `e = d - 4` with integer
coefficients; higher powers are left out. For the computation, `e` is replaced by the number `P`
near `2 ^ 416`, modulo `P ^ 14`. The coefficients are then the digits to the base `P`, between
`-P / 2` and `P / 2`.

* `sector`: the multipliers of one sector, by elimination in the order of the text;
* `box`: the number of a multiplier in the tables, with `2 ^ 416` in place of `d - 4`.

**Text.** The letters `A-Z`, `a-z`, `0-9`, `+`, `/` stand for six bits each, the lowest first. The
text has, with the number of bits in brackets:

* the number of the functions (10);
* the multiplier of the target, and those of the functions;
* the sectors. A sector starts with the number `n` of its rows (18), the family (3), the number of
  its codes (10) and the codes (14 each). A code below `20` is the relation `5 i + j` by parts; the
  code `20 + u` is the change `u` in the text of the moves. Then follow the widths `we` (4) and
  `wc` (4), and for each of the 14 digits of a seed the smallest value (4) and a width (3);
* the rows of the sector: the place of the code (`wc`), the digits of the seed, each lowered by the
  smallest value, and the equation (`we`). The value `0` is a stored multiplier, `i + 1` is the
  label of the term `i` of the row; if all bits are one, the label follows (60);
* the stored multipliers of the sector, in the order of the rows;
* at the end `0` (18).

A multiplier starts with the lowest power `z` of `d - 4` (4), a width `w` (9) and a shift `s` (9).
Then follow `14 - z` numbers with `w` bits; `2 ^ (w - 1)` is subtracted from each of them, and the
result is multiplied by `2 ^ s`.
-/

public meta section

namespace QED.FourLoop.LoopB.Gen

/-! ### Numbers modulo `P ^ 14` -/

/-- The number which stands for `d - 4`. It is prime, but this is not used. -/
def P : Int := 2 ^ 416 - 435

/-- `P` as a natural number. -/
def Pn : Nat := P.toNat

/-- The modulus. -/
def PN : Int := P ^ 14

/-- The modulus as a natural number. -/
def PNn : Nat := PN.toNat

/-- The representative of `x` with the smallest absolute value. -/
@[inline] def red (x : Int) : Int := Int.bmod x PNn

/-- A coefficient `x` with `a x = gcd a b` modulo `b`, by the algorithm of Euclid. -/
partial def bezout (a b x y : Int) : Int :=
  if b == 0 then x else let q := a / b; bezout b (a - q * b) y (x - q * y)

/-- From an inverse `x` of `u` modulo `P ^ n` to an inverse modulo `P ^ 14`. -/
partial def lift (u x : Int) (n : Nat) : Int :=
  if n ≥ 14 then x % PN else
    let q := P ^ (2 * n)
    lift u ((x * (2 - u * x)) % q) (2 * n)

/-- The inverse of a number which is not divisible by `P`. -/
def inv (u : Int) : Int := lift u (bezout (u % P) P 1 0 % P) 1

/-- The number of a polynomial, given by its coefficients. -/
def ofPoly (a : Array Int) : Int := a.foldr (fun c r => r * P + c) 0

/-- The number of a multiplier with `2 ^ 416` in place of `d - 4`, and the largest number of bits
of a coefficient. -/
def box (x : Int) : Int × Nat := Id.run do
  let mut x := x
  let mut r : Int := 0
  let mut s := 0
  let mut m := 0
  for _ in [0:14] do
    let c := Int.bmod x Pn
    m := max m c.natAbs
    r := r + c * 2 ^ s
    s := s + 416
    x := (x - c) / P
  return (r, if m == 0 then 0 else m.log2 + 1)

/-! ### Elimination -/

/-- A sum of unknowns or of labels with coefficients. -/
abbrev Sum := Array (Nat × Int)

/-- For each label the sum of the contributions so far. -/
abbrev Res := Std.HashMap Nat Int

/-- `a * f + g` from the place `j` of `g` on; both are sorted by the numbers of the unknowns. -/
def merge (f : Int) (a g : Sum) (j : Nat) : Sum := Id.run do
  let mut o : Sum := Array.mkEmpty (a.size + g.size)
  let mut j := j
  for (s, v) in a do
    while j < g.size && g[j]!.1 < s do
      o := o.push g[j]!
      j := j + 1
    let w := f * v
    if j < g.size && g[j]!.1 == s then
      let z := (g[j]!.2 + w) % PN
      if z != 0 then o := o.push (s, z)
      j := j + 1
    else o := o.push (s, w % PN)
  while j < g.size do
    o := o.push g[j]!
    j := j + 1
  return o

/-- One more contribution to a label. -/
@[inline] def addRes (R : Res) (x : Nat) (z : Int) : Res := R.alter x fun o => some (o.getD 0 + z)

/-- **The multipliers of one sector.** The row `i` has the terms `tm[i]` and the equation of the
label `eq[i]`; if this is `0`, its multiplier is the next one of `st`. The equation of a row can
have the unknowns of earlier rows. The function returns the multipliers, the new contributions, and
the inverses which are known, because many pivots occur several times. -/
def sector (tm : Array Sum) (eq : Array Nat) (st : Array Int) (R : Res)
    (iv : Std.HashMap Int Int) : Except String (Array Int × Res × Std.HashMap Int Int) := do
  let n := tm.size
  let mut R := R
  let mut iv := iv
  let mut k := 0
  let mut y : Array Int := Array.replicate n 0
  let mut pos : Std.HashMap Nat Nat := {}
  -- the stored multipliers
  for i in [0:n] do
    let x := eq[i]!
    if x == 0 then
      let z := st[k]!
      k := k + 1
      y := y.set! i z
      for (l, c) in tm[i]! do R := addRes R l (c * z)
    else pos := pos.insert x i
  -- the equations
  let mut col : Array Sum := Array.replicate n #[]
  for i in [0:n] do
    if eq[i]! != 0 then
      for (l, c) in tm[i]! do
        if let some p := pos[l]? then
          col := col.modify p fun g =>
            if g.size > 0 && g[g.size - 1]!.1 == i then
              g.modify (g.size - 1) fun (i, d) => (i, d + c)
            else g.push (i, c)
  -- each unknown as a sum of later ones
  let mut sol : Array (Int × Sum) := Array.replicate n (0, #[])
  for i in [0:n] do
    let x := eq[i]!
    if x != 0 then
      let mut g := col[i]!
      let mut j := 0
      let mut r := R.getD x 0
      R := R.erase x
      col := col.set! i #[]
      while j < g.size && g[j]!.1 < i do
        let (s, c) := g[j]!
        let (r', a) := sol[s]!
        r := r + c * r'
        if a.isEmpty then j := j + 1 else
          g := merge c a g (j + 1)
          j := 0
      if j ≥ g.size || g[j]!.1 != i then throw s!"the equation of the label {x} has no pivot"
      let c := g[j]!.2
      let w ← match iv[c]? with
        | some w => pure w
        | none =>
          if c % P == 0 then throw s!"the pivot of the label {x} is divisible by d - 4"
          let w := -(inv c)
          iv := iv.insert c w
          pure w
      sol := sol.set! i (red (r * w), (g.extract (j + 1) g.size).map fun (s, v) =>
        (s, (v * w) % PN))
  -- the values, from the last row to the first
  for q in [0:n] do
    let i := n - 1 - q
    if eq[i]! != 0 then
      let (r, a) := sol[i]!
      let z := if a.isEmpty then r else red (a.foldl (fun z (s, v) => z + v * y[s]!) r)
      y := y.set! i z
      if z != 0 then
        for (l, c) in tm[i]! do
          if !pos.contains l then R := addRes R l (c * z)
  return (y, R, iv)

/-! ### Reading the text -/

/-- The six bits of a letter. -/
@[inline] def six (c : UInt8) : UInt8 :=
  if c ≥ 97 then c - 71 else if c ≥ 65 then c - 65 else if c ≥ 48 then c + 4
    else if c == 43 then 62 else 63

/-- The text as numbers of 24 bits, with some zeros at the end. -/
def words (l : Array String) : Array UInt32 := Id.run do
  let mut o : Array UInt32 := Array.mkEmpty (l.foldl (fun s x => s + x.utf8ByteSize) 0 / 4 + 4)
  let mut k := 0
  let mut v : UInt32 := 0
  for s in l do
    let b := s.toUTF8
    for i in [0:b.size] do
      v := v ||| ((six b[i]!).toUInt32 <<< (6 * k.toUInt32))
      k := k + 1
      if k == 4 then
        o := o.push v
        k := 0
        v := 0
  o := o.push v
  return o ++ Array.replicate 4 0

/-- `w ≤ 72` bits from the bit `p` on. -/
@[inline] def bits (a : Array UInt32) (p w : Nat) : Nat :=
  let q := p / 24
  ((a[q]!.toNat ||| (a[q + 1]!.toNat <<< 24) ||| (a[q + 2]!.toNat <<< 48) |||
    (a[q + 3]!.toNat <<< 72)) >>> (p % 24)) &&& (1 <<< w - 1)

/-- Any number `w` of bits from the bit `p` on. -/
def bigBits (a : Array UInt32) (p w : Nat) : Nat := Id.run do
  let q := p / 24
  let n := (p % 24 + w + 23) / 24
  let mut r := 0
  for i in [0:n] do r := r <<< 24 ||| a[q + (n - 1 - i)]!.toNat
  return (r >>> (p % 24)) &&& (1 <<< w - 1)

/-- A multiplier, and the place after it. -/
def readMul (a : Array UInt32) (p : Nat) : Int × Nat := Id.run do
  let z := bits a p 4
  let w := bits a (p + 4) 9
  let s := bits a (p + 13) 9
  let p := p + 22
  let n := 14 - z
  let v := bigBits a p (n * w)
  let b : Nat := 2 ^ (w - 1)
  let mut r : Int := 0
  for i in [0:n] do r := r * P + (((v >>> ((n - 1 - i) * w)) % 2 ^ w : Nat) : Int) - (b : Int)
  return (r * 2 ^ s * P ^ z, p + n * w)

/-- A sector of the text. -/
structure Sec where
  /-- The family. -/
  fam : Nat
  /-- The codes. -/
  codes : Array Nat
  /-- For each row the code, the seed, the equation, and the label if it is written out. -/
  rows : Array (Nat × Nat × Nat × Nat)
  /-- The stored multipliers. -/
  st : Array Int

/-- One sector from the bit `p` on, and the place after it; `none` at the end of the text. -/
def readSec (a : Array UInt32) (p : Nat) : Option (Sec × Nat) := Id.run do
  let h := bits a p 31
  let n := h % 2 ^ 18
  if n == 0 then return none
  let nc := h / 2 ^ 21
  let mut p := p + 31
  let mut cs := Array.mkEmpty nc
  for _ in [0:nc] do
    cs := cs.push (bits a p 14)
    p := p + 14
  let we := bits a p 4
  let wc := bits a (p + 4) 4
  p := p + 8
  -- the smallest values together, and for each digit its place in the row, its mask and its place
  -- in the seed
  let mut lo := 0
  let mut fs : List (Nat × Nat × Nat) := []
  let mut b := wc
  for i in [0:14] do
    let x := bits a p 7
    p := p + 7
    lo := lo + (x % 16) <<< (4 * i)
    let w := x / 16
    if w > 0 then
      fs := (b, 2 ^ w - 1, 4 * i) :: fs
      b := b + w
  let mc := 2 ^ wc - 1
  let me := 2 ^ we - 1
  let tot := b + we
  let mut rs := Array.mkEmpty n
  let mut ns := 0
  for _ in [0:n] do
    let v := bits a p tot
    p := p + tot
    let s := fs.foldl (fun s (b, m, d) => s + (((v >>> b) &&& m) <<< d)) lo
    let e := v >>> b
    if e == 0 then ns := ns + 1
    if e == me && me != 0 then
      rs := rs.push (cs[v &&& mc]!, s, e, bits a p 60)
      p := p + 60
    else rs := rs.push (cs[v &&& mc]!, s, e, 0)
  let mut st := #[]
  for _ in [0:ns] do
    let (x, p') := readMul a p
    st := st.push x
    p := p'
  return some (⟨h / 2 ^ 18 % 8, cs, rs, st⟩, p)

/-- **The text**: the multipliers of the target and of the functions, and the sectors. -/
def readText (l : Array String) : Array Int × Array Sec := Id.run do
  let a := words l
  let nf := bits a 0 10
  let mut p := 10
  let mut g := #[]
  for _ in [0:nf + 1] do
    let (x, p') := readMul a p
    g := g.push x
    p := p'
  let mut o := #[]
  while true do
    match readSec a p with
    | some (s, p') =>
      o := o.push s
      p := p'
    | none => break
  return (g, o)

end QED.FourLoop.LoopB.Gen

end
