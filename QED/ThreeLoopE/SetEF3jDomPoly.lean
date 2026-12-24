/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.IBPCertPoly
public import QED.ThreeLoopE.SetEF3jTable
public import QED.ThreeLoopE.SetEF3jDomInt

/-!
# The numerators of the forest terms of f3j

A numerator is a polynomial in `u = V⁻¹`, `v = W⁻¹`, `w = T⁻¹`, in the electron fractions
`x, y, z` of the three blocks, and in `d`. It is stored as a sorted `LinComb` whose label
`[i, j, k, a, c, b]` stands for `u ^ i v ^ j w ^ k x ^ a z ^ c y ^ b`. The common factor
`-(d - 1) (d - 2)` of the mean is left out.

The operations of the forest are maps of such polynomials.

* `jpP` (ultraviolet, all loops of `{1, 2, 4, 5}`): the part of degree three in `u, v`.
* `jpC4` (soft, the lines `0` and `3`): the part of degree one in `z` and zero in `w`, with `z`
  replaced by the full mean `E[D₃] / 2` of the lifted label; `4 (E[D₃] / 2) = 4 z - 2 z² + d w`.
  The inner factor `jpK` is the leading coefficient of the numerator of f3j itself.
* `jpA2` (ultraviolet, the lines `2` and `5`, on-shell mass): `u (c₀ + c₁ x)` is kept, and
  `M ρ / 2` is added, with `M = ((d + 2) c₀ + 4 c₁) / ((d + 2) (d - 1))` and
  `ρ = x (2 - x) (2 + (d - 2) x)`; everything is multiplied by `2 (d + 2) (d - 1)`. Here `M` is the
  mass coefficient in the on-shell scheme, for every `d`: `c₀ + c₁ x = M f / 2 + N s` with the mass
  row `f = 2 + (d² - 4) x / 2` and the non-mass self-energy shape `s = (d + 2) x - 4`
  (`jShape_split`). The shape is that of `docs/campaign/SETE-MARGINS-D.md`, section 2, which
  corrects the shape `3 x - 2` of `SETE-RESIDUAL.md`, 9b.1; the two are proportional at `d = 4`.
* `jpD` (soft, the lines `0, 1, 3, 4`): `16 h · 4 E[D₃ D₄]`, the lift of the plain label.

This file contains the computable definitions.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert

/-! ### Products -/

/-- Sum of labels; a missing entry counts as zero. -/
def jpLab : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => Int.add a b :: jpLab l m

/-- Product by one term. -/
def jpShift (t : List ℤ × Poly) (l : LinComb) : LinComb :=
  l.map fun s => (jpLab t.1 s.1, Poly.mul t.2 s.2)

/-- Product. The shorter factor should come first. -/
def jpMul (m l : LinComb) : LinComb := LinComb.sumTree 12 (m.map fun t => jpShift t l)

/-- Sum of a list of combinations with integer weights in `d`. -/
def jpSum (ls : List (Poly × LinComb)) : LinComb :=
  LinComb.sumTree 12 (ls.map fun s => LinComb.smul s.1 s.2)

/-! ### The numerator of f3j -/

/-- The coefficients of `(1 - r) ^ n`. -/
def jpBin : ℕ → Poly
  | 0 => [1]
  | n + 1 => Poly.mul [1, -1] (jpBin n)

/-- The terms `cₑ r ^ e` of `p` times a polynomial with label `f e`, from the exponent `e` on. -/
def jpPow (f : ℤ → List ℤ) (q : Poly) : ℤ → Poly → LinComb
  | _, [] => []
  | e, c :: p => (f e, Poly.smul c q) :: jpPow f q (Int.add e 1) p

/-- Replace the last variable `R` of every label by `1 - r` and move it to the front:
`[k, l, e] ↦ [e', k, l]`. -/
def jpFlip (l : LinComb) : LinComb :=
  LinComb.sumTree 12 (l.map fun t => match t.1 with
    | [a, c, b] => jpPow (fun e => [e, a, c]) t.2 0 (jpBin b.toNat)
    | _ => [t])

/-- The rows of one block, with the photon fractions in the order `[X, Z, Y]`. -/
def jpBlk (l : List JRow) : LinComb :=
  l.map fun r => ([.ofNat r.1, .ofNat r.2.2.1, .ofNat r.2.1], r.2.2.2)

/-- The numerator of f3j without the factor `-(d - 1) (d - 2)`: the table with the photon
fractions `X, Y, Z` replaced by `1 - x, 1 - y, 1 - z`. -/
def jpN : LinComb :=
  jTable.flatMap fun b => (jpFlip (jpFlip (jpFlip (jpBlk b.2)))).map fun t =>
    (.ofNat b.1.1 :: .ofNat b.1.2.1 :: .ofNat b.1.2.2 :: t.1, t.2)

/-! ### The operations -/

/-- The part of degree three in `u, v`. -/
def jpP (l : LinComb) : LinComb :=
  l.filter fun t => match t.1 with
    | i :: j :: _ => intIsZero (Int.add (Int.add i j) (-3))
    | _ => false

/-- The inner factor `K` of the soft operation `C` of the lines `0, 3`: the leading coefficient
of the numerator of f3j along `C`, that is the coefficient of `z ^ 1 w ^ 0`.

`K` is not pointwise `-8` times the lifted numerator of the two-loop family f2b. That the two have
the same integral over the inner parameters is an offline result; it is not proved in Lean and it
is not used here. With the numerator of f2b in place of `K` the leading parts along `C` do not
cancel, and the bound fails on the ray `(0, 2, 2, 1, 2, 2)` in dimension four (offline). -/
def jpK (l : LinComb) : LinComb :=
  l.filterMap fun t => match t.1 with
    | [i, j, k, a, c, b] =>
      bif intIsZero k && intIsZero (Int.add c (-1)) then some ([i, j, k, a, 0, b], t.2) else none
    | _ => none

/-- `2 E[D₃] = 4 z - 2 z² + d w`. -/
def jpE : LinComb :=
  [([0, 0, 0, 0, 1, 0], [4]), ([0, 0, 0, 0, 2, 0], [-2]), ([0, 0, 1, 0, 0, 0], [0, 1])]

/-- Four times the soft operation of the lines `0, 3`. -/
def jpC4 (l : LinComb) : LinComb := jpMul jpE (jpK l)

/-- `(d + 2) (d - 1) = d² + d - 2`. -/
def jpDen : Poly := [-2, 1, 1]

/-- `ρ = 4 x + (2 d - 6) x² + (2 - d) x³`. -/
def jpRho : LinComb :=
  [([0, 0, 0, 1], [4]), ([0, 0, 0, 2], [-6, 2]), ([0, 0, 0, 3], [2, -1])]

/-- The part of degree one in `u`. -/
def jpU (l : LinComb) : LinComb :=
  l.filter fun t => match t.1 with
    | i :: _ => intIsZero (Int.add i (-1))
    | _ => false

/-- The mass numerator `(d + 2) c₀ + 4 c₁` of the part `u (c₀ + c₁ x)`: its terms from `x ^ a`,
with weight `w`. -/
def jpM (a : ℤ) (w : Poly) (l : LinComb) : LinComb :=
  l.filterMap fun t => match t.1 with
    | [i, j, k, a', c, b] =>
      bif intIsZero (Int.add i (-1)) && intIsZero (Int.sub a' a) then
        some ([0, j, k, 0, c, b], Poly.mul w t.2) else none
    | _ => none

/-- `2 (d + 2) (d - 1)` times the ultraviolet operation of the lines `2, 5`. -/
def jpA2 (l : LinComb) : LinComb :=
  LinComb.add (LinComb.smul (Poly.smul 2 jpDen) (jpU l))
    (jpMul jpRho (LinComb.add (jpM 0 [2, 1] l) (jpM 1 [4] l)))

/-- `h = u (4 (d - 2) - (d² - 4) x) + (2 d - 4) x³ - 8 x`. -/
def jpH : LinComb :=
  [([0, 0, 0, 1, 0, 0], [-8]), ([0, 0, 0, 3, 0, 0], [-4, 2]), ([1, 0, 0, 0, 0, 0], [-8, 4]),
    ([1, 0, 0, 1, 0, 0], [4, 0, -1])]

/-- `4 E[D₃ ²] - 4 E[D₃]`, with `E[D₃] = m + d w / 2`, `m = 2 z - z²` and
`E[D₃ ²] = m² + d m w + (d² + 2 d) w² / 4 - 2 (z - 1)² w`. -/
def jpE2 : LinComb := jpSum
  [([1], [([0, 0, 0, 0, 2, 0], [16]), ([0, 0, 0, 0, 3, 0], [-16]), ([0, 0, 0, 0, 4, 0], [4]),
      ([0, 0, 1, 0, 0, 0], [-8]), ([0, 0, 1, 0, 1, 0], [16, 8]), ([0, 0, 1, 0, 2, 0], [-8, -4]),
      ([0, 0, 2, 0, 0, 0], [0, 2, 1])]),
    ([-2], jpE)]

/-- `4 E[D₃ D₄] = (1 - y)² (4 E[D₃ ²] - 4 E[D₃]) + (2 + d v) 2 E[D₃]`. -/
def jpE34 : LinComb := LinComb.add
  (jpMul [([0, 0, 0, 0, 0, 0], [1]), ([0, 0, 0, 0, 0, 1], [-2]), ([0, 0, 0, 0, 0, 2], [1])] jpE2)
  (jpMul [([0, 0, 0, 0, 0, 0], [2]), ([0, 1, 0, 0, 0, 0], [0, 1])] jpE)

/-- The soft term of the lines `0, 1, 3, 4`. -/
def jpD : LinComb := LinComb.smul [16] (jpMul jpH jpE34)

/-! ### The numerators of the four exponents -/

/-- `2 (d + 2) (d - 1)`. -/
def jpS : Poly := Poly.smul 2 jpDen

/-- `8 (d + 2) (d - 1)` times the numerator at the exponent `(1, 1)`. -/
def jpN1 : LinComb := LinComb.smul (Poly.smul 4 jpS) jpN

/-- `8 (d + 2) (d - 1)` times the numerator of `A + D - A D`. -/
def jpN2 : LinComb :=
  jpSum [([4], jpA2 jpN), (Poly.smul 4 jpS, jpD), ([-4], jpA2 jpD)]

/-- `8 (d + 2) (d - 1)` times the numerator of `P + C - P C`. -/
def jpN3 : LinComb :=
  jpSum [(Poly.smul 4 jpS, jpP jpN), (jpS, jpC4 jpN), (Poly.neg jpS, jpP (jpC4 jpN))]

/-- `8 (d + 2) (d - 1)` times the numerator of `P A + A C - P A C + C D - A C D`. -/
def jpN4 : LinComb :=
  jpSum [([4], jpA2 (jpP jpN)), ([1], jpA2 (jpC4 jpN)), ([-1], jpA2 (jpP (jpC4 jpN))),
    (jpS, jpC4 jpD), ([-1], jpA2 (jpC4 jpD))]

/-! ### The regrouping by finite differences -/

/-- Differenced in both parameters. -/
def jpY1 : LinComb := jpN4

/-- Differenced in `s` at `t = 1`. -/
def jpY2 : LinComb := jpSum [([1], jpN2), ([-1], jpN4)]

/-- Differenced in `t` at `s = 1`. -/
def jpY3 : LinComb := jpSum [([1], jpN3), ([-1], jpN4)]

/-- Taken at the exponent `(1, 1)`. -/
def jpY4 : LinComb := jpSum [([1], jpN1), ([-1], jpN2), ([-1], jpN3), ([1], jpN4)]

/-! ### Factors `1 - y`

The rows below are the polynomials in `y` at fixed exponents of the other variables. The division
is not trusted: `jpBack` expands the result again, and the kernel compares. -/

/-- Fill `n` zero coefficients. -/
def jpZeros : ℕ → List Poly → List Poly
  | 0, l => l
  | n + 1, l => [] :: jpZeros n l

/-- Group the terms of a sorted combination into rows `(prefix, first exponent, coefficients)`. -/
def jpRows : LinComb → List (List ℤ × ℤ × List Poly)
  | [] => []
  | t :: ts => match t.1 with
    | [i, j, k, a, c, b] => match jpRows ts with
      | (q, b', cs) :: rs => match labelCmp q [i, j, k, a, c] with
        | .eq => (q, b, t.2 :: jpZeros (Int.toNat (Int.sub (Int.sub b' b) 1)) cs) :: rs
        | _ => ([i, j, k, a, c], b, [t.2]) :: (q, b', cs) :: rs
      | [] => [([i, j, k, a, c], b, [t.2])]
    | _ => jpRows ts

/-- Division of `acc + Σ cₑ y ^ e` by `1 - y`, if exact. -/
def jpDiv (acc : Poly) : List Poly → Option (List Poly)
  | [] => bif Poly.isZero acc then some [] else none
  | c :: cs => match jpDiv (Poly.add acc c) cs with
    | some r => some (Poly.add acc c :: r)
    | none => none

/-- Divide by `1 - y` as often as possible, at most `n` times. -/
def jpDivs : ℕ → List Poly → ℕ × List Poly
  | 0, l => (0, l)
  | n + 1, l => match jpDiv [] l with
    | some r => match jpDivs n r with
      | (m, r') => (m + 1, r')
    | none => (0, l)

/-- The monomials of a row. -/
def jpOut (q : List ℤ) (m : ℕ) : ℤ → List Poly → List (Poly × JMon)
  | _, [] => []
  | b, c :: cs => match q with
    | [i, j, k, a, z] => bif Poly.isZero c then jpOut q m (Int.add b 1) cs else
        (c, ⟨i, j, k, a, 0, b, .ofNat m, z, 0⟩) :: jpOut q m (Int.add b 1) cs
    | _ => []

/-- A combination as a list of monomials with factors `1 - y`. -/
def jpSplit (l : LinComb) : List (Poly × JMon) :=
  (jpRows l).flatMap fun r => match jpDivs 4 r.2.2 with
    | (m, cs) => jpOut r.1 m r.2.1 cs

/-- The expansion of one monomial with a factor `(1 - y) ^ b'`. -/
def jpBack (t : Poly × JMon) : LinComb :=
  jpPow (fun e => [t.2.i, t.2.j, t.2.k, t.2.a, t.2.c, Int.add t.2.b e]) t.1 0 (jpBin t.2.b'.toNat)

/-! ### The checks -/

/-- The monomials of the derivative in `s`. -/
def jpDs (m : JMon) : List JMon :=
  m.mul ⟨-1, 1, 0, 1, 1, 0, 0, 0, 0⟩ :: m.mul ⟨-1, 0, 0, 1, 1, 1, 0, 0, 0⟩ ::
  m.mul ⟨-1, 0, 0, 1, 1, 2, 0, 0, 0⟩ :: m.mul ⟨-1, 0, 1, 1, 1, 0, 2, 0, 1⟩ ::
  m.mul ⟨-1, 0, 0, 1, 1, 0, 2, 1, 1⟩ :: m.mul ⟨-1, 0, 0, 1, 1, 0, 2, 2, 1⟩ ::
  ((bif intIsZero m.b then [] else [m.mul ⟨-1, 1, 0, 1, 1, -1, 1, 0, 0⟩]) ++
    bif intIsZero m.c then [] else [m.mul ⟨-1, 0, 1, 1, 1, 0, 2, -1, 1⟩])

/-- The monomials of the derivative in `t`. -/
def jpDt (m : JMon) : List JMon :=
  m.mul ⟨0, -1, 1, 0, 0, 1, 1, 0, 0⟩ :: m.mul ⟨0, -1, 0, 0, 0, 1, 1, 1, 0⟩ ::
  m.mul ⟨0, -1, 0, 0, 0, 1, 1, 2, 0⟩ ::
  bif intIsZero m.c then [] else [m.mul ⟨0, -1, 1, 0, 0, 1, 1, -1, 0⟩]

/-- Whether an integer is positive, decided by constructors. -/
def jpPos : ℤ → Bool
  | .ofNat n => !Nat.beq n 0
  | .negSucc _ => false

theorem jpPos_iff {a : ℤ} : jpPos a = true ↔ 0 < a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [jpPos]
    | succ n => exact ⟨fun _ => Int.natCast_pos.2 n.succ_pos, fun _ => rfl⟩
  | negSucc n => simp [jpPos, Int.not_lt.2 (Int.negSucc_lt_zero n).le]

theorem jp_sub_eq (a b : ℤ) : Int.sub a b = a - b := rfl

/-- The condition `jdCk` in a form that reduces fast in the kernel. The arguments are the triples
of the exponents. -/
def jpCk (i j k a a' b b' c n : ℤ) (si ti lx ly : Bool) (θ φ : ℤ) : Bool :=
  jpPos (Int.sub (Int.sub 3 i) θ) && jpPos (Int.sub (Int.add (Int.sub 6 j) θ) φ) &&
  jpPos (Int.add (Int.sub 6 k) φ) &&
  jpPos (Int.sub (Int.add (Int.sub c 3) (Int.add k k)) φ) &&
  (bif lx then jpPos (Int.add (Int.add a (Int.add i i)) θ) else
    jpPos (Int.sub (Int.add a' 3) θ) && jpPos (Int.add i 10)) &&
  (bif ly then jpPos (Int.add (Int.sub (Int.add (Int.sub b 3) (Int.add j j)) θ) φ) else
    jpPos (Int.sub (Int.add b' 3) φ) && jpPos (Int.add j 10)) &&
  (!si || jpPos (Int.sub 3 θ)) && (!ti || jpPos (Int.sub (Int.add n 3) φ))

/-- The gate powers that are tried, in thirds. -/
def jpGate : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The condition `jdOk` in a form that reduces fast in the kernel. -/
def jpOk (si ti : Bool) (m : JMon) : Bool :=
  [true, false].all fun lx => [true, false].all fun ly =>
    jpGate.any fun θ => jpGate.any fun φ =>
      jpCk (Int.mul 3 m.i) (Int.mul 3 m.j) (Int.mul 3 m.k) (Int.mul 3 m.a) (Int.mul 3 m.a')
        (Int.mul 3 m.b) (Int.mul 3 m.b') (Int.mul 3 m.c) (Int.mul 3 (.ofNat m.n)) si ti lx ly
        (.ofNat θ) (.ofNat φ)

theorem jdOk_of_jpOk {si ti : Bool} {m : JMon} (h : jpOk si ti m = true) :
    jdOk si ti m = true := by
  simp only [jpOk, jdOk, List.all_eq_true, List.any_eq_true] at h ⊢
  intro lx hx ly hy
  obtain ⟨θ, hθ, φ, hφ, h⟩ := h lx hx ly hy
  have b1 : θ < 10 := by simp only [jpGate, List.mem_cons, List.not_mem_nil, or_false] at hθ; omega
  have b2 : φ < 10 := by simp only [jpGate, List.mem_cons, List.not_mem_nil, or_false] at hφ; omega
  refine ⟨θ, List.mem_range.2 b1, φ, List.mem_range.2 b2, ?_⟩
  simp only [jpCk, Bool.and_eq_true, jpPos_iff, jp_sub_eq, Poly.int_add_eq, Poly.int_mul_eq,
    Int.ofNat_eq_natCast] at h
  simp only [jdCk, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · cases lx
    · simp only [Bool.cond_false, Bool.and_eq_true, jpPos_iff] at h5
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · simp only [Bool.cond_true, jpPos_iff] at h5
      simp only [ite_true, decide_eq_true_eq]
      omega
  · cases ly
    · simp only [Bool.cond_false, Bool.and_eq_true, jpPos_iff] at h6
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · simp only [Bool.cond_true, jpPos_iff] at h6
      simp only [ite_true, decide_eq_true_eq]
      omega
  · cases si
    · simp
    · simp only [Bool.not_true, Bool.false_or, jpPos_iff, decide_eq_true_eq] at h7 ⊢
      omega
  · cases ti
    · simp
    · simp only [Bool.not_true, Bool.false_or, jpPos_iff, decide_eq_true_eq] at h8 ⊢
      omega

/-- The split form of `l` has the same expansion as `l`. -/
def jpId (l : LinComb) : Bool :=
  (LinComb.add (LinComb.smul [-1] l) (LinComb.sumTree 12 ((jpSplit l).map jpBack))).isEmpty

/-- The test `f` holds for the monomials of the split form of `l`. -/
def jpAll (f : JMon → Bool) (l : LinComb) : Bool :=
  (jpSplit l).all fun t => Nat.beq t.2.n 0 && f t.2

/-- The two checks together. -/
def jpChk (f : JMon → Bool) (l : LinComb) : Bool := jpId l && jpAll f l

theorem jpChk_of {f : JMon → Bool} {l : LinComb} (h₁ : jpId l = true) (h₂ : jpAll f l = true) :
    jpChk f l = true := by rw [jpChk, h₁, h₂]; rfl

end QED.ThreeLoopE.SetEF3j
