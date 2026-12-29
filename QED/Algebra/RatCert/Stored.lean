/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.StoredFun
public import QED.Algebra.RatCert.Table

/-!
# Stored labels: definitions

`StoredValue.val` is the value of a label by its functions, and `laneValue` the value of a column
divided by the denominator of its lane. `StoredSound` says that an accepted label has the same value
in the table of the sector.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

noncomputable section

/-! ### The value of a stored label -/

open QED.Algebra.RowCert (Pol2 ev)

/-- A factor as a polynomial. -/
def Factor.pol (F : Factor) : Pol2 := F.p.pol - F.n.pol

/-- The digit `m` of a block, a number between `-2 ^ (b - 1)` and `2 ^ (b - 1) - 1`. -/
def DigitBlock.dig (B : DigitBlock) (m : ℕ) : ℤ := (B.x / 2 ^ (B.b * m) % 2 ^ B.b : ℕ) - 2 ^
    (B.b - 1)

/-- The polynomial in the rows `o, ..., o + a - 1` of a block. -/
def DigitBlock.pol (B : DigitBlock) (o a : ℕ) : Pol2 := ofDigits (fun i j => B.dig (B.z * (o + j) +
    i)) B.z a

/-- The numerator of the function `p`. -/
def StoredValue.num (V : StoredValue) (p : ℕ) : Pol2 := withBlock V.B (shortField V.x p 448)
    (fun b => b.pol (shortField V.x p 464) (shortField V.x p 480)) 0

/-- The product of an integer and the powers of the factors, 5 bits for each of 64 factors. -/
def denominator (Fs : ℕ → Factor) (x y : ℂ) (k E : ℕ) : ℂ := k * ∏ i ∈ Finset.range 64,
    ev x y (Fs i).pol ^ (E / 32 ^ i % 32)

/-- **The value of a label**: the sum over its functions, `J κ` is the value of the column with the
key `κ`. -/
def StoredValue.val (Fs : ℕ → Factor) (J : ℕ → ℂ) (x y : ℂ) (V : StoredValue) : ℂ :=
    ∑ p ∈ Finset.range V.n,
  ev x y (V.num p) / denominator Fs x y (functionInteger V.x p) (columnAndPowers V.x p / 2 ^ 64) * J
      (columnAndPowers V.x p % 2 ^ 64)

/-- The value of the lane `t` of the group `g`: the column divided by the denominator of the lane.
-/
def laneValue (Fs : ℕ → Factor) (J : ℕ → ℂ) (x y : ℂ) (T : ℕ → ℕ) (g t : ℕ) : ℂ :=
  J (columnAndPowers (T g) t % 2 ^ 64) / denominator Fs x y (functionInteger (T g) t)
      (columnAndPowers (T g) t / 2 ^ 64)

/-- **An accepted stored label has the value of its functions.** -/
def StoredSound : Prop := ∀ (Fs : ℕ → Factor) (P : ℕ → PackParams) (G : ℕ) (T : ℕ → ℕ)
    (t : PlainLabel),
  (∀ g < G, checkParams (P g) = true) → checkPlainShape G T t = true → (∀ g < G, checkPlainInGroup
      Fs P g t = true) →
  ∀ (J : ℕ → ℂ) (x y : ℂ), (∀ i < 64, ev x y (Fs i).pol ≠ 0) →
    tableValue P G (laneValue Fs J x y T) x y t.L = t.V.val Fs J x y

/-! ### The statements for the parts -/

/-- **A block in a class**: the rows of a numerator and its offsets, as values of polynomials. -/
def BlockSound : Prop := ∀ (c : DigitClass) (V : StoredValue) (p : ℕ), checkBlocks V.B = true →
  (∀ b, withBlock V.B (shortField V.x p 448) (fun b => some b) none = some b → b.b ≤ c.w ∧
      b.z ≤ c.nz) →
  (numeratorDigits c V p : ℤ) - numeratorBias c V p = ev ((2 : ℤ) ^ c.w) (2 ^ (c.w * c.nz))
      (V.num p)

/-- **A cofactor**: its value in a class, its size, and its value at a point. -/
def CofactorSound : Prop := ∀ (Fs : ℕ → Factor) (c : DigitClass) (f : Cofactor), checkCofactor Fs c
    f = true → cofactorOrdered f = true → cofactorPowers f < 2 ^ 320 →
  ∃ q : Pol2, ∃ b dz de : ℕ, b ≤ 270000 ∧ dz ≤ 250000 ∧ de ≤ 250000 ∧ cofactorBounds Fs f = b +
      2 ^ 20 * dz + 2 ^ 40 * de ∧
    Fac q (2 ^ b) dz de ∧ ev ((2 : ℤ) ^ c.w) (2 ^ (c.w * c.nz)) q = cofactorValue f ∧
    ∀ x y : ℂ, ev x y q = denominator Fs x y (cofactorInteger f) (cofactorPowers f)

/-- **The lanes of a label in a group**, from the parts. -/
def StoredFromParts : Prop := BlockSound → CofactorSound → StoredSound

end

end QED.Algebra.RatCert.Replay

end
