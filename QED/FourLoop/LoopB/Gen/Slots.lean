/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelNumber
public meta import QED.FourLoop.LoopB.Gen.Stages

/-!
# The multipliers of a certificate, with slots of any size

The programs of `Gen/Solve.lean` and `Gen/Stages.lean` compute with polynomials in `e = d - 4` whose
coefficients have less than `414` bits: `e` is replaced by a number near `2 ^ 416`. The programs of
this file are the same, but the size of the slots and the number of the powers of `e` are
parameters, the structure `Slots`. Nothing has to be trusted here: the kernel tests the finished
tables.

* `Slots.of s n`: the numbers for slots of `s` bits, where `s` is `416`, `640`, `832` or `1024`, and
  for polynomials with the powers `e ^ 0`, ..., `e ^ (n - 1)`. The coefficients can have at most
  `s - 3` bits;
* `Slots.solve`: the multipliers of one sector, as `solveSector`;
* `Slots.readText`: the text of a certificate, as `readText`. A multiplier in the text with the
  lowest power `z` has `n - z` numbers;
* `Slots.places`, `Slots.pack`: a multiplier as a number which has only as many bits as needed.
-/

public meta section

namespace QED.FourLoop.LoopB.Gen

/-! ### The slots -/

/-- The numbers for slots of `s` bits. -/
structure Slots where
  /-- The number of the bits. -/
  s : Nat
  /-- The number of the powers of `e = d - 4`. -/
  n : Nat
  /-- The number `P` near `2 ^ s` which stands for `d - 4`. -/
  P : Int
  /-- The same as a natural number. -/
  Pn : Nat
  /-- The modulus `P ^ n`. -/
  PN : Int
  /-- The same as a natural number. -/
  PNn : Nat
  /-- The powers `P ^ 0`, `P ^ 1`, ..., `P ^ n`. -/
  pow : Array Nat
  /-- `2 ^ (s - 2)` in each place, for the base `P`. -/
  half : Int
  /-- One in each place, for the base `2 ^ s`. -/
  one : Nat
  /-- `2 ^ (s - 2)` in each place, for the base `2 ^ s`. -/
  mid : Nat
  /-- `2 ^ (s - 2) - 1` in each place, for the base `2 ^ s`. -/
  low : Nat

instance : Inhabited Slots := ⟨⟨0, 1, 1, 1, 1, 1, #[], 0, 0, 0, 0⟩⟩

/-- The distance of the number `P` from `2 ^ s`, for the possible `s`. The numbers `P` are prime,
but this is not used. -/
def Slots.dist : List (Nat × Nat) := [(416, 435), (640, 305), (832, 143), (1024, 105)]

/-- The number `h` in each of `n` places, for the base `b`. -/
def rep (n b h : Nat) : Nat := (List.range n).foldl (fun r _ => r * b + h) 0

/-- The numbers for `n` slots of `s` bits. -/
def Slots.of (s n : Nat) : Option Slots := (Slots.dist.lookup s).map fun c =>
  let p : Nat := 2 ^ s - c
  { s, n, P := (p : Int), Pn := p, PN := (p : Int) ^ n, PNn := p ^ n
    pow := (Array.range (n + 1)).map (p ^ ·)
    half := rep n p (2 ^ (s - 2))
    one := rep n (2 ^ s) 1
    mid := rep n (2 ^ s) (2 ^ (s - 2))
    low := rep n (2 ^ s) (2 ^ (s - 2) - 1) }

/-- The representative of `x` with the smallest absolute value. -/
@[inline] def Slots.red (B : Slots) (x : Int) : Int := Int.bmod x B.PNn

/-- From an inverse `x` of `u` modulo `P ^ n` to an inverse modulo the whole
modulus. -/
partial def Slots.lift (B : Slots) (u x : Int) (n : Nat) : Int :=
  if n ≥ B.n then x % B.PN else
    let q := B.P ^ (2 * n)
    B.lift u ((x * (2 - u * x)) % q) (2 * n)

/-- The inverse of a number which is not divisible by `P`. -/
def Slots.inv (B : Slots) (u : Int) : Int := B.lift u (bezout (u % B.P) B.P 1 0 % B.P) 1

/-- The number of a polynomial, given by its coefficients. -/
def Slots.ofPoly (B : Slots) (a : Array Int) : Int := a.foldr (fun c r => r * B.P + c) 0

/-- The coefficients of the number `x`. -/
def Slots.coeffs (B : Slots) (x : Int) : Array Int := Id.run do
  let mut x := x
  let mut r := Array.mkEmpty B.n
  for _ in [0:B.n] do
    let c := Int.bmod x B.Pn
    r := r.push c
    x := (x - c) / B.P
  return r

/-- The value of a multiplier at `2 ^ W`. -/
def Slots.atSlots (B : Slots) (W : Nat) (x : Int) : Int :=
  (B.coeffs x).foldr (fun c r => r * 2 ^ W + c) 0

/-- The sum of the absolute values of the coefficients of the number `c`. -/
def Slots.absSum (B : Slots) (c : Int) : Nat :=
  if c.natAbs < 2 ^ 64 then c.natAbs else (B.coeffs c).foldl (fun r c => r + c.natAbs) 0

/-! ### Elimination -/

/-- `a * f + g` from the place `j` of `g` on; both are sorted by the numbers of the unknowns. -/
def Slots.merge (B : Slots) (f : Int) (a g : Sum) (j : Nat) : Sum := Id.run do
  let mut o : Sum := Array.mkEmpty (a.size + g.size)
  let mut j := j
  for (s, v) in a do
    while j < g.size && g[j]!.1 < s do
      o := o.push g[j]!
      j := j + 1
    let w := f * v
    if j < g.size && g[j]!.1 == s then
      let z := (g[j]!.2 + w) % B.PN
      if z != 0 then o := o.push (s, z)
      j := j + 1
    else o := o.push (s, w % B.PN)
  while j < g.size do
    o := o.push g[j]!
    j := j + 1
  return o

/-- **The multipliers of one sector.** The row `i` has the equation of the label `eq[i] - 1`; if
`eq[i] = 0`, its multiplier is the next one of `st`. The equation of a row can have the unknowns of
earlier rows. The table `pos` has for a label the number `b + i + 1` if its equation belongs to the
row `i`, and at most `b` if it has no equation in this sector. The function returns the multipliers,
the new contributions, the table `pos`, and the inverses which are known, because many pivots occur
several times. -/
def Slots.solve (B : Slots) (tm : Terms) (eq : Array Nat) (st : Array Int) (b : Nat) (R : Array Int)
    (pos : Array Nat) (iv : Std.HashMap Int Int) :
    Except String (Array Int × Array Int × Array Nat × Std.HashMap Int Int) := do
  let ⟨tS, tL, tC⟩ := tm
  let n := eq.size
  let mut R := R
  let mut pos := pos
  let mut iv := iv
  let mut k := 0
  let mut y : Array Int := Array.replicate n 0
  -- the stored multipliers
  for i in [0:n] do
    let x := eq[i]!
    if x == 0 then
      let z := st[k]!
      k := k + 1
      y := y.set! i z
      R := addAll tL tC z tS[i]! tS[i + 1]! R
    else pos := pos.set! (x - 1) (b + i + 1)
  -- the equations
  let mut col : Array Sum := Array.replicate n #[]
  for i in [0:n] do
    if eq[i]! != 0 then col := addCols tL tC pos b i tS[i]! tS[i + 1]! col
  -- each unknown as a sum of later ones
  let mut sol : Array (Int × Sum) := Array.replicate n (0, #[])
  for i in [0:n] do
    let x := eq[i]!
    if x != 0 then
      let mut g := col[i]!
      let mut j := 0
      let mut r := R[x - 1]!
      R := R.set! (x - 1) 0
      col := col.set! i #[]
      while j < g.size && g[j]!.1 < i do
        let (s, c) := g[j]!
        let (r', a) := sol[s]!
        r := r + c * r'
        if a.isEmpty then j := j + 1 else
          g := B.merge c a g (j + 1)
          j := 0
      if j ≥ g.size || g[j]!.1 != i then throw s!"the equation of the row {b + i} has no pivot"
      let c := g[j]!.2
      let w ← match iv[c]? with
        | some w => pure w
        | none =>
          if c % B.P == 0 then throw s!"the pivot of the row {b + i} is divisible by d - 4"
          let w := -(B.inv c)
          iv := iv.insert c w
          pure w
      sol := sol.set! i (B.red (r * w), (g.extract (j + 1) g.size).map fun (s, v) =>
        (s, (v * w) % B.PN))
  -- the values, from the last row to the first
  for q in [0:n] do
    let i := n - 1 - q
    if eq[i]! != 0 then
      let (r, a) := sol[i]!
      let z := if a.isEmpty then r else B.red (a.foldl (fun z (s, v) => z + v * y[s]!) r)
      y := y.set! i z
      if z != 0 then R := addOpen tL tC pos b z tS[i]! tS[i + 1]! R
  return (y, R, pos, iv)

/-! ### Reading the text -/

/-- A multiplier, and the place after it. -/
def Slots.readMul (B : Slots) (a : Array UInt32) (p : Nat) : Int × Nat := Id.run do
  let z := bits a p 4
  let w := bits a (p + 4) 9
  let s := bits a (p + 13) 9
  let p := p + 22
  let n := B.n - z
  let v := bigBits a p (n * w)
  let b : Nat := 2 ^ (w - 1)
  let mut r : Int := 0
  for i in [0:n] do r := r * B.P + (((v >>> ((n - 1 - i) * w)) % 2 ^ w : Nat) : Int) - (b : Int)
  return (r * 2 ^ s * B.P ^ z, p + n * w)

/-- One sector from the bit `p` on, and the place after it; `none` at the end of the text. -/
def Slots.readSec (B : Slots) (a : Array UInt32) (p : Nat) :
    Option (Sec × Nat) := Id.run do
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
    let (x, p') := B.readMul a p
    st := st.push x
    p := p'
  return some (⟨h / 2 ^ 18 % 8, cs, rs, st⟩, p)

/-- **The text**: the multipliers of the target and of the functions, and the sectors. -/
def Slots.readText (B : Slots) (l : Array String) : Array Int × Array Sec := Id.run do
  let a := words l
  let nf := bits a 0 10
  let mut p := 10
  let mut g := #[]
  for _ in [0:nf + 1] do
    let (x, p') := B.readMul a p
    g := g.push x
    p := p'
  let mut o := #[]
  while true do
    match B.readSec a p with
    | some (s, p') =>
      o := o.push s
      p := p'
    | none => break
  return (g, o)

/-! ### Multipliers with as many bits as needed -/

/-- The number with `2 ^ s` in place of `P`, for `x < P ^ k`. -/
partial def Slots.split (B : Slots) (k x : Nat) : Nat :=
  if k ≤ 1 then x else
    let h := k / 2
    let p := B.pow[h]!
    B.split h (x % p) ||| B.split (k - h) (x / p) <<< (h * B.s)

/-- From `k` places with `v` bits to `k` places with `w` bits. The entries must fit. -/
partial def respaceN (v w k x : Nat) : Nat :=
  if k ≤ 1 then x else
    let h := k / 2
    respaceN v w h (x % 2 ^ (h * v)) ||| respaceN v w (k - h) (x >>> (h * v)) <<< (h * w)

/-- The bits of all `k` places of `s` bits together. -/
partial def orAll (s k f : Nat) : Nat :=
  if k ≤ 1 then f % 2 ^ s else
    let h := (k + 1) / 2
    orAll s h (f ||| f >>> (h * s))

/-- The coefficients of `x`, with `2 ^ (s - 2)` added to each of them, in places of `s` bits. If a
coefficient is not between `-2 ^ (s - 2)` and `2 ^ (s - 2) - 1`, then one of the places is at least
`2 ^ (s - 1)`. -/
def Slots.places (B : Slots) (x : Int) : Nat := B.split B.n ((x + B.half) % B.PN).toNat

/-- The number of the bits of the longest coefficient, for the places `y`. A number `c < 0` counts
as `-c - 1`. If one of the coefficients is too long for the slots, then the result is larger than
`s - 3`. -/
def Slots.longest (B : Slots) (y : Nat) : Nat :=
  let neg := ((y >>> (B.s - 2)) &&& B.one) ^^^ B.one
  let m := (neg <<< (B.s - 2)) - neg
  let f := ((y &&& B.low) ^^^ m) ||| (((y >>> (B.s - 1)) &&& B.one) <<< (B.s - 2))
  let f := orAll B.s B.n f
  if f == 0 then 0 else f.log2 + 1

/-- The number of the bits before the coefficients in the data of a row: the data of `record`, the
lowest order `z` with 5 bits, and the width `w` with 10 bits. -/
def rowBits : Nat := headBits + 15

/-- A row with the places `y` and the longest coefficient `h`, with the other data `x` as in
`record`: these data, the lowest order `z`, the width `w = h + 1`, and `n - z` coefficients with
`w` bits each, where `2 ^ (w - 1)` is added to each coefficient. The second result is the number of
the bits. -/
def Slots.pack (B : Slots) (y h x : Nat) : Nat × Nat :=
  let d := y ^^^ B.mid
  if d == 0 then (B.n <<< headBits ||| x, rowBits) else
    let z := (d ^^^ (d &&& (d - 1))).log2 / B.s
    let w := h + 1
    let y := (y - B.one * (2 ^ (B.s - 2) - 2 ^ h)) >>> (z * B.s)
    (((respaceN B.s w (B.n - z) y <<< 10 ||| w) <<< 5 ||| z) <<< headBits ||| x,
      rowBits + (B.n - z) * w)

/-- Some numbers in one number, the first one in the lowest bits. Each comes with its number of
bits. -/
def concatAll (a : Array (Nat × Nat)) : Nat := Id.run do
  let mut a := a
  while a.size > 1 do
    let c := a
    a := (Array.range ((c.size + 1) / 2)).map fun i =>
      let (x, m) := c[2 * i]!
      let (y, n) := c[2 * i + 1]?.getD (0, 0)
      (x ||| y <<< m, m + n)
  return (a[0]?.getD (0, 0)).1

end QED.FourLoop.LoopB.Gen

end
