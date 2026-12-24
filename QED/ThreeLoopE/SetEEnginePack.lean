/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngineSound

/-!
# A fast check of letter certificates

`LetterCert.check` normalizes lists of terms; for a letter with thousands of terms this is too slow
in the kernel. `LetterCert.packedCheck` checks the same polynomial identity by evaluating it at one
point: the atom `i` is replaced by `2 ^ (bits * wᵢ)`, where `wᵢ` are the weights of the mixed radix
`rad`. An integer polynomial whose exponents are below `rad` and whose coefficients have absolute
sum below `2 ^ bits` is zero as soon as its value at this point is zero.

The value is not formed as one huge integer. It is kept as a list of pairs `(key, z)`, standing
for `Σ z * 2 ^ (bits * slots * key)`, sorted by `key`. The terms should be sorted, and the atoms
ordered, so that the last atoms (those with `wᵢ < slots`) are packed into the integers `z`;
soundness never depends on this.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

namespace Pack

/-- Parameters of the packed check. -/
structure Par where
  /-- Strict bounds of the exponents of the atoms in all products: the mixed radix. -/
  rad : List ℕ
  /-- Bounds of the exponents of the atoms in the large polynomials. -/
  big : List ℕ
  /-- Number of slots of one packed integer. -/
  slots : ℕ
  /-- Number of bits of one slot. -/
  bits : ℕ

/-- Product of the entries. -/
def lprod : List ℕ → ℕ
  | [] => 1
  | d :: D => Nat.mul d (lprod D)

/-- The weights of the mixed radix `D`: the weight of an entry is the product of the later ones. -/
def weights : List ℕ → List ℕ
  | [] => []
  | _ :: D => lprod D :: weights D

/-- The number `Σ mᵢ wᵢ` of a monomial. -/
def code : Mono → List ℕ → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | e :: m, w :: W => bif Nat.beq e 0 then code m W else Nat.add (Nat.mul e w) (code m W)

/-- `z * 2 ^ k`. -/
def shl : ℤ → ℕ → ℤ
  | .ofNat a, k => .ofNat (Nat.shiftLeft a k)
  | .negSucc a, k => .negSucc (Nat.sub (Nat.shiftLeft (Nat.succ a) k) 1)

/-- A packed polynomial: `(key, z)` stands for `z * 2 ^ (bits * (slots * key))`. -/
abbrev PPoly := List (ℕ × ℤ)

/-- Merge step (compare `CPoly.addCons`). -/
def addCons (t : ℕ × ℤ) (ts : PPoly) (rec : PPoly → PPoly) : PPoly → PPoly
  | [] => t :: ts
  | u :: us =>
    bif Nat.blt t.1 u.1 then t :: rec (u :: us)
    else bif Nat.beq t.1 u.1 then
      let c := Int.add t.2 u.2
      bif intIsZero c then rec us else (t.1, c) :: rec us
    else u :: addCons t ts rec us

/-- Sum of packed polynomials. -/
def add : PPoly → PPoly → PPoly
  | [], q => q
  | t :: ts, q => addCons t ts (add ts) q

/-- One round of pairwise sums. -/
def pairs : List PPoly → List PPoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => add p q :: pairs rest

/-- Balanced sum: `fuel` rounds of pairwise sums, then a right fold. -/
def sumTree : ℕ → List PPoly → PPoly
  | 0, ps => ps.foldr add []
  | k + 1, ps =>
    match ps with
    | [] => []
    | [p] => p
    | p :: q :: rest => sumTree k (pairs (p :: q :: rest))

/-- Pieces of `n` entries (`fuel` of them, then the rest). -/
def pieces {α : Type} (n : ℕ) : ℕ → List α → List (List α)
  | 0, l => [l]
  | k + 1, l => bif l.isEmpty then [] else l.take n :: pieces n k (l.drop n)

/-- Put one more coded term in front of a packed polynomial. -/
def push (p : Par) (t : ℕ × ℤ) (r : PPoly) : PPoly :=
  let k := Nat.div t.1 p.slots
  let z := shl t.2 (Nat.mul p.bits (Nat.mod t.1 p.slots))
  match r with
  | [] => [(k, z)]
  | u :: r' => bif Nat.beq u.1 k then (k, Int.add z u.2) :: r' else (k, z) :: u :: r'

/-- The terms of `P` (`o = none`) or of its derivative in the atom `i` (`o = some i`), coded. -/
def coded (W : List ℕ) (o : Option ℕ) (P : CPoly) : List (ℕ × ℤ) :=
  match o with
  | none => P.map fun t => (code t.1 W, t.2)
  | some i => P.foldr (fun t r => bif Nat.beq (t.1.getD i 0) 0 then r else
      (Nat.sub (code t.1 W) (W.getD i 0), Int.mul (.ofNat (t.1.getD i 0)) t.2) :: r) []

/-- The packed form of `P` or of a derivative, made from pieces of 64 terms. -/
def pack (p : Par) (W : List ℕ) (o : Option ℕ) (P : CPoly) : PPoly :=
  sumTree 40 ((pieces 64 1000 P).map fun q => (coded W o q).foldr (push p) [])

/-- Product with one coded term. -/
def mulT (p : Par) (t : ℕ × ℤ) (Q : PPoly) : PPoly :=
  let k := Nat.div t.1 p.slots
  let s := Nat.mul p.bits (Nat.mod t.1 p.slots)
  Q.map fun u => (Nat.add k u.1, shl (Int.mul t.2 u.2) s)

/-- A sum of products: `(P, [(o, A), …])` stands for `Σ A * ∂ₒ P`, `∂ₒ` the derivative in the
atom `i` for `o = some i` and the identity for `o = none`. -/
abbrev Prods := List (CPoly × List (Option ℕ × CPoly))

/-- The products of one large polynomial, packed. -/
def products (p : Par) (W : List ℕ) (e : CPoly × List (Option ℕ × CPoly)) : List PPoly :=
  e.2.flatMap fun u =>
    let Q := pack p W u.1 e.1
    u.2.map fun t => mulT p (code t.1 W, t.2) Q

/-- Sum of the absolute values of the coefficients. -/
def norm1 (P : CPoly) : ℕ :=
  (pieces 64 1000 P).foldr
    (fun q s => Nat.add (q.foldr (fun t r => Nat.add (Int.natAbs t.2) r) 0) s) 0

/-- Every exponent is at most the bound. -/
def degLe : Mono → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | e :: m, b :: B => bif Nat.ble e b then degLe m B else false

/-- The exponents plus `B` stay strictly below `D`. -/
def room : Mono → List ℕ → List ℕ → Bool
  | [], [], [] => true
  | [], b :: B, d :: D => bif Nat.blt b d then room [] B D else false
  | e :: m, b :: B, d :: D => bif Nat.blt (Nat.add e b) d then room m B D else false
  | _, _, _ => false

/-- The factor by which a derivative can increase the sum of the coefficients. -/
def normFac (B : List ℕ) : Option ℕ → ℕ
  | none => 1
  | some i => B.getD i 0

/-- The size conditions: exponents below `rad`, sum of the coefficients below `2 ^ bits`. -/
def sizeOk (p : Par) (L : Prods) : Bool :=
  (L.all fun e => (e.1.all fun t => degLe t.1 p.big) &&
      e.2.all fun u => u.2.all fun t => room t.1 p.big p.rad) &&
    Nat.blt (L.foldr (fun e s => Nat.add (Nat.mul (norm1 e.1)
      (e.2.foldr (fun u r => Nat.add (Nat.mul (norm1 u.2) (normFac p.big u.1)) r) 0)) s) 0)
      (Nat.pow 2 p.bits)

/-- The fast check that a sum of products is the zero polynomial. -/
def isZero (p : Par) (L : Prods) : Bool :=
  let W := weights p.rad
  sizeOk p L && (sumTree 40 (L.flatMap (products p W))).all fun u => intIsZero u.2

end Pack

open Pack

/-- `kDen * data - kNum * value - Σ ibp - Σ mult * rel` as a sum of products, for a table with
`n` atoms. -/
def LetterCert.prods (n : ℕ) (T : Table) (C : LetterCert) : Prods :=
  (C.data, [(none, C.kDen)]) :: (C.value, [(none, CPoly.smul (-1) C.kNum)]) ::
    (C.prim.map fun q => (q.2, (none, ([], -1) :: CPoly.smul (-1) (T.dlog q.1)) ::
      (List.range n).flatMap fun i =>
        bif (T.datom q.1 i).isEmpty then [] else [(some i, CPoly.smul (-1) (T.datom q.1 i))])) ++
    List.zipWith (fun m r => (m, [(none, CPoly.smul (-1) r)])) C.mult T.rels

/-- The fast check of a certificate, for the same types as `LetterCert.check`. -/
def LetterCert.packedCheck (p : Par) (T : Table) (C : LetterCert) : Bool :=
  C.kNum.usesOnly T.consts && C.kDen.usesOnly T.consts && C.prim.all (fun q => q.1 < T.n) &&
    isZero p (C.prods p.rad.length T)

/-- **Soundness of the fast check** (statement): the conclusion of `LetterCert.Sound`, from
`packedCheck` with any parameters. -/
def LetterCert.PackedSound (p : Par) (T : Table) (C : LetterCert) : Prop :=
  ∀ S : Block T, C.packedCheck p T = true → ∀ x₀ ∈ orth (Fin T.n), C.kDen.eval (S.pt x₀) ≠ 0 →
    IntegrableOn (fun x => C.data.eval (S.pt x) * S.w x) (orth (Fin T.n)) ∧
      S.val C.data = C.kNum.eval (S.pt x₀) / C.kDen.eval (S.pt x₀) * S.val C.value

end QED.ThreeLoopE.Engine
