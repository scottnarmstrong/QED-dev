/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CoefficientCancellation
public import QED.DimReg.GaussCert.Relation
public import QED.DimReg.GaussCert.Exchange

/-!
# Integral Rows

How to read a packed row as a sum of integrals, including checks for integration by parts and
changes of variables.
-/

@[expose] public section

open QED.DimReg.GaussCert Finset Filter Topology QED.Algebra.CompactCert
open scoped Asymptotics
namespace QED.FourLoop.GroupV.Relations
/-! ### Values of the labels of the table, value of a row -/
/-- A label of the table has 14 digits of 8 bits, power plus 8, and above them the number `f` of a
family of
this table; `fam` is the list of the hosts of these families. The result is the packed label of the
hosts: 14 digits of 4 bits, power plus 6, and above them the number of the host. -/
def unp (fam : List ℕ) (L : ℕ) : ℕ := fam.getD (L / 2 ^ 112) 0 * 16 ^ 14 + ∑ a ∈ range 14, (L / 2 ^
    (8 * a) % 256 - 2) * 16 ^ a
/-- The value of a label of the table in the dimension `d`, at the parameter `1` (on the mass
shell). -/
noncomputable def labVal (P : Prob) (fam : List ℕ) (d : ℝ) (L : ℕ) : ℂ := P.packVal 14 d 1 (unp fam
    L)
/-- The value of the row `(c, r)`: the sum of coefficient times value `V` of the label. In a segment
of
the kind `E` the coefficients have the additional factor `-e` with `e = d - 4`. -/
noncomputable def rowSum (T : Tr) (V : ℕ → ℂ) (e : ℂ) (c r : ℕ) : ℂ :=
  ∑ p ∈ (allPl T).filter (fun p => p.c = c ∧ p.r = r), (p.sc T : ℂ) * (if segE T p.c p.g = true then
      -e else 1) * V (p.lab T)
/-- The multiplier with the number `v` as a Laurent polynomial in `e`, orders `-11` to `4` (without
the
common denominator of all multipliers). -/
noncomputable def lam (v : ℕ) (e : ℂ) : ℂ := ∑ k ∈ range 16, (zd v k : ℂ) * e ^ ((k : ℤ) - 11)
/-- The multiplier of the row `(c, r)`. -/
noncomputable def mu (T : Tr) (c r : ℕ) (e : ℂ) : ℂ := lam ((dat T c).v.sel r) e

/-! ### 1. The certificate as an identity -/
/-! ### 2. Rows that are relations of integration by parts

A template is given in readable form: a list of segments, each a list of lanes. -/
/-- `Σ_{a < 14, a ∈ s} x 2^(16 + 8 a)`: the number `x` in the digits of a label which are in the bit
mask `s`. -/
def digs (s x : ℕ) : ℕ := ((List.range 14).map fun a => if s.testBit a then x * 2 ^ (16 + 8 * a)
    else 0).sum
/-- One term of a template: the label is the label of the row with the shift `up - 2` in each of the
14 digits of 8 bits;
the coefficient is `± (c + Σ z |n a|)` over the entries `(a, z)` of `f`, with the minus sign if
`neg`. -/
structure Ln where
  neg : Bool
  c : ℕ
  up : ℕ
  f : List (ℕ × ℕ)
deriving DecidableEq, Repr, Inhabited
/-- The entry `a` of the shift of a term. -/
def upAt (up a : ℕ) : ℤ := (up / 2 ^ (8 * a) % 256 : ℕ) - 2
/-- Interprets a sign bit as an integer multiplier. -/
def sgn (neg : Bool) : ℤ := if neg then -1 else 1
deriving instance DecidableEq for Sg
/-- The numbers of a segment: lane `t + 1` belongs to the term `t`, `J` is the number of the first
term; `s` are the lines
(bit mask) with powers that are not negative, all other powers are not positive. -/
def encI (s st J : ℕ) (l : List Ln) : Sg :=
  let sm := fun (g : Ln × ℕ → ℕ) => (l.zipIdx.map g).sum
  .I (1 + sm fun u => 2 ^ (192 * (u.2 + 1)))
    (ones (192 * st) 32 * sm fun u => (u.1.up * 2 ^ 16 + (J + u.2) * 2 ^ 133 + u.1.c + (if u.1.neg
        then 2 ^ 190 else 0)) * 2 ^ (192 * (u.2 + 1)))
    (sm fun u => (u.1.f.map fun w => if s.testBit w.1 then w.2 * 2 ^ (192 * (u.2 + 1) - 16 - 8 *
        w.1) else 0).sum)
    (sm fun u => (u.1.f.map fun w => if s.testBit w.1 then 0 else w.2 * 2 ^ (192 * (u.2 + 1) - 16 -
        8 * w.1)).sum)
    (ones (192 * st) 32 * sm fun u => if u.1.f.isEmpty then 0 else 255 * 2 ^ (192 * (u.2 + 1)))
/-- The numbers of the segment with the term `-(d - 4) c` at the label of the row. -/
def encE (st c : ℕ) : Sg := .E (ones (192 * st) 32 * ((digs (2 ^ 14 - 1) 2 + (16 * 63 * 4 + 2) * 2 ^
    133 + c) * 2 ^ 192))
/-- The numbers of all segments of a template; `cE = 0` if there is no segment `E`. -/
def encR (s st cE : ℕ) (gs : List (List Ln)) : List Sg := (gs.zipIdx.map fun u => encI s st (32 *
    u.2) u.1) ++ if cE = 0 then [] else [encE st cE]
/-- An entry of a linear form: shift, number of the variable (`14`: no variable), factor `d - 4` or
not, coefficient. -/
abbrev Ent := List ℤ × ℕ × Bool × ℤ
/-- The sum of coefficients at one shift, variable index and dimension flag. -/
def total (l : List Ent) (sh : List ℤ) (a : ℕ) (e : Bool) : ℤ := ((l.filter fun u => u.1 == sh &&
    u.2.1 == a && u.2.2.1 == e).map fun u => u.2.2.2).sum
/-- `A` times the first list is `B` times the second one, as linear forms. -/
def sameL (A B : ℤ) (l m : List Ent) : Bool := (l ++ m).all fun u => A * total l u.1 u.2.1 u.2.2.1
    == B * total m u.1 u.2.1 u.2.2.1
/-- The entries of a template. -/
def entI (s cE : ℕ) (gs : List (List Ln)) : List Ent :=
  (gs.flatten.flatMap fun l => let sh := (List.range 14).map (upAt l.up); (sh, 14, false, sgn l.neg
      * l.c) :: l.f.map fun w => (sh, w.1, false, sgn l.neg * w.2 * if s.testBit w.1 then 1 else
      -1))
    ++ [(List.replicate 14 0, 14, true, -(cE : ℤ))]
/-- The entries of a list of terms at the parameter `1`. -/
def entT (ts : List Term) : List Ent := ts.flatMap fun u => u.lin.map fun w => (u.sh, w.2.1, w.1 ==
    1, w.2.2)
/-- **The test of a template** (once for each template): the numbers `S` of the template belong to
the readable form `gs`, `cE`, and
`A` times this form is `B` times the relation `(i, j)` of the family `k`, term for term. -/
def relOk (P : Prob) (k : ℕ) (q : Scal) (i j : ℕ) (A B : ℤ) (s st cE : ℕ) (gs : List (List Ln)) (S :
    List Sg) : Bool :=
  decide (S = encR s st cE gs) && decide (A ≠ 0) && decide (2 ≤ st) && decide (s < 2 ^ (P.sec k).N)
      && decide (cE < 2 ^ 16) && decide (gs.length ≤ 63) &&
  (gs.all fun l => decide (l.length < st) && decide (l.length ≤ 32) && l.all fun u => decide (u.up <
      2 ^ 112) && decide (u.c + 7 * (u.f.map Prod.snd).sum < 2 ^ 16) &&
    decide ((u.f.map Prod.snd).sum ≤ 32) && (u.f.all fun w => decide (w.1 < 14)) && (List.range
        14).all fun a => decide (-1 ≤ upAt u.up a ∧ upAt u.up a ≤ 1)) &&
  sameL A B (entI s cE gs) (entT (P.relTerms k q 0 i j))
/-- `Σ_{r < n} (x + r 2^146) 2^(Y r)`. -/
def rowNo (Y n x : ℕ) : ℕ := ((List.range n).map fun r => (x + r * 2 ^ 146) * 2 ^ (Y * r)).sum
/-- **The test of the seeds** (once for each chunk): the rows below `n` have the powers `u - v` with
`u ≤ 7` in the lines of `s`,
`v ≤ 5` in the other variables, the family `f`, and the number `32 c + r`. -/
def seedOk (s f c : ℕ) (a : Dat) : Bool :=
  let Y := 192 * a.st; let O := ones Y a.n
  decide (a.n ≤ 32) && decide (f < 32) && decide (a.c6 = ones Y a.n * digs (2 ^ 14 - 1) 6) &&
  decide (a.U = Nat.land a.U (O * digs s 7) + rowNo Y a.n (f * 2 ^ 128 + 32 * c * 2 ^ 146)) &&
  decide (a.D = Nat.land a.D (ones Y a.n * digs (2 ^ 14 - 1 - s) 7)) && decide (Nat.land (a.D + ones
      Y a.n * digs (2 ^ 14 - 1) 2) (ones Y a.n * digs (2 ^ 14 - 1) 8) = 0)
/-! ### 3. Rows that are moves -/
/-- One term of a template of moves: `own`: at the label of the row, else at the image. -/
structure LnM where
  own : Bool
  neg : Bool
  c : ℕ
  sh : List ℤ
deriving DecidableEq, Repr, Inhabited
/-- `Σ sh_a 256^a`. -/
def shB (sh : List ℤ) : ℤ := sh.foldr (fun x y => x + 256 * y) 0
/-- The numbers of a segment of moves; the shift of the digits is `sh`, with entries from `-6` to
`0`. -/
def encM (st J : ℕ) (l : List LnM) : Sg :=
  let sm := fun (g : LnM × ℕ → ℕ) => (l.zipIdx.map g).sum
  .M (sm fun u => if u.1.own then 0 else 2 ^ (192 * u.2))
    (ones (192 * st) 32 * ((l.zipIdx.map fun (u : LnM × ℕ) => (((digs (2 ^ 14 - 1) 2 + (J + u.2) * 2
        ^ 133 + u.1.c + (if u.1.neg then 2 ^ 190 else 0) : ℕ) : ℤ) + shB u.1.sh * 2 ^ 16) * 2 ^ (192
        * u.2)).sum).toNat)
    (sm fun u => if u.1.own then 2 ^ (192 * u.2) else 0)
/-- The map of the labels: the digits in the masks are moved by the number of bits (left, right),
the other digits are constant. -/
def imF (st gb : ℕ) (grp : List (ℕ × ℕ × ℕ)) (K : ℕ) : ℕ :=
  List.rec (Nat.mul (ones (Nat.mul 192 st) 32) gb) (fun u _ ih => Nat.add (Nat.shiftRight
      (Nat.shiftLeft (Nat.land K (Nat.mul (ones (Nat.mul 192 st) 32) u.1)) u.2.1) u.2.2) ih) grp
/-- The digits which the map moves to the digit `b`. -/
def srcs (grp : List (ℕ × ℕ × ℕ)) (b : ℕ) : List ℕ := grp.flatMap fun u => (List.range 14).filter
    fun a => u.1 / 2 ^ (16 + 8 * a) % 256 == 255 && 8 * a + u.2.1 == 8 * b + u.2.2
/-- The bit mask of the lines of a change of the momenta. -/
def lsMask (m : Chg) : ℕ := ((m.ls.map Prod.fst).dedup.map fun a => 2 ^ a).sum
/-- **The test of a template of moves** (once for each template): `A` times the readable form `gs`
is `B` times the relation of the change
of the momenta `m` for labels whose other variables have the powers `- (digits of w)`. `f1`, `f0`
are the numbers of the families in this table. -/
def moveOk (m : Chg) (w : ℕ) (A B : ℤ) (f0 gb : ℕ) (grp : List (ℕ × ℕ × ℕ)) (st : ℕ) (gs : List
    (List LnM)) (S : List Sg) : Bool :=
  decide (S = gs.zipIdx.map fun u => encM st (32 * u.2) u.1) && decide (A ≠ 0) && decide (w < 16 ^
      14) && decide (digSum 14 w ≤ 6) && decide (f0 < 32) &&
  ((List.range 14).all fun a => decide (dgt w a = 0) || !(m.ls.map Prod.fst).contains a) && decide
      (gs.length ≤ 63) &&
  (gs.all fun l => decide (l.length ≤ st) && decide (l.length ≤ 32) && l.all fun u => decide
      (u.sh.length = 14) && decide (u.c < 2 ^ 16) && (!u.own || decide (u.sh = List.replicate 14 0))
      &&
    (u.sh.all fun x => decide (x ≤ 0)) && decide (-u.sh.sum ≤ digSum 14 w)) &&
  -- no lane is negative
  (gs.zipIdx.all fun l => l.1.zipIdx.all fun u => decide (0 ≤ ((digs (2 ^ 14 - 1) 2 + (32 * l.2 +
      u.2) * 2 ^ 133 : ℕ) : ℤ) + shB u.1.sh * 2 ^ 16)) &&
  -- the images
  decide (gb / 2 ^ 128 = f0) && decide (gb % 2 ^ 16 = 0) && (grp.all fun u => decide (u.2.1 = 0 ∨
      u.2.2 = 0) && decide (u.2.1 % 8 = 0 ∧ u.2.2 % 8 = 0) &&
    decide (u.1 = (((List.range 14).filter fun a => u.1 / 2 ^ (16 + 8 * a) % 256 == 255).map fun a
        => 255 * 2 ^ (16 + 8 * a)).sum + if u.2.1 = 0 ∧ u.2.2 = 0 then (2 ^ 24 - 1) * 2 ^ 146 else
        0) &&
    (List.range 14).all fun a => u.1 / 2 ^ (16 + 8 * a) % 256 == 0 || (decide (u.2.2 ≤ 8 * a) &&
        decide (8 * a + u.2.1 < 112 + u.2.2))) &&
  decide ((grp.filter fun u => u.2.1 == 0 && u.2.2 == 0).length = 1) &&
  ((List.range 14).all fun b => match srcs grp b with
    | [] => decide (gb / 2 ^ (16 + 8 * b) % 256 = 6) && !(m.ls.map Prod.snd).contains b
    | [a] => decide (gb / 2 ^ (16 + 8 * b) % 256 = 0) && (m.ls.contains (a, b) || (!(m.ls.map
        Prod.fst).contains a && !(m.ls.map Prod.snd).contains b && dgt w a == 0))
    | _ => false) &&
  -- the coefficients
  decide (A * ((gs.flatten.filter (·.own)).map fun u => sgn u.neg * u.c).sum = B * (m.D : ℤ) ^
      digSum 14 w) &&
  sameL (-A) B ((gs.flatten.filter fun u => !u.own).map fun u => (u.sh, 14, false, sgn u.neg * u.c))
    ((expn m.fs w).map fun u => ((List.range 14).map fun b => -(dgt (u.1 / 16) b : ℤ), 14, false,
        u.2))
/-- **The test of the labels of moves** (once for each chunk). -/
def seedM (m : Chg) (w f1 c : ℕ) (a : Dat) : Bool :=
  let Y := 192 * a.st; let O := ones Y a.n; let L := lsMask m
  decide (a.n ≤ 32) && decide (f1 < 32) && decide (a.c6 = 0) && decide (a.D = 0) &&
  decide (a.U = Nat.land a.U (O * digs L 15) + rowNo Y a.n (((List.range 14).map fun x => if
      L.testBit x then 0 else (6 - dgt w x) * 2 ^ (16 + 8 * x)).sum + f1 * 2 ^ 128 + 32 * c * 2 ^
      146)) &&
  decide (Nat.land (Nat.land a.U (O * digs L 15) + O * digs L (16 - digSum 14 w)) (O * digs L 16) =
      O * digs L 16)
end QED.FourLoop.GroupV.Relations
