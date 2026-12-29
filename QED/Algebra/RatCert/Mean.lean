/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.MeanFun
public import QED.Algebra.RatCert.ReplaySplit
public import QED.Algebra.CompactCert.Label
public import Mathlib.Analysis.Complex.Basic

/-!
# The meaning of a relation between labels: definitions

The parts of the test have a meaning at a point `(z, e)`, for a value `F κ` of each label `κ`: a
true relation (`TemplateTrue`), a true change of the momenta (`MomentumChangeTrue`), a zero sector
(`ZeroSectorTrue`). `CheckSourceSound` says that a row is true if it passes the test and the parts
are true. The proof is in `MeanSound`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

/-! ### The meaning of the parts, at one point `(z, e)`, for a value `F κ` of each label `κ` -/

open QED.Algebra.CompactCert (dgt)

/-- The field `k`. -/
def fieldAt (A k : ℕ) : ℕ := A / 2 ^ (40 * k) % 2 ^ 40

/-- The coefficient that a number stands for. -/
noncomputable def fieldValue (z e : ℂ) (A : ℕ) : ℂ := ∑ k ∈ Finset.range 16, (fieldAt A k : ℂ) * z ^
    (k % 8) * e ^ (k / 8)

/-- All 14 digits are at most 14. -/
def DigitsLe (x : ℕ) : Prop := ∀ a < 14, dgt x a ≤ 14

/-- The terms of a change: sign, number, bits, distance. -/
def MoveTerms.list : MoveTerms → List (Bool × ℕ × ℕ × ℕ)
  | .z => []
  | .c neg r b s l => (neg, r, b, s) :: l.list

/-- The sum of the terms of a change with the base label `y`. -/
noncomputable def MoveTerms.val (F : ℕ → ℂ) (z : ℂ) (y : ℕ) (l : MoveTerms) : ℂ :=
  (l.list.map fun u => (if u.1 then -1 else 1) * (u.2.1 : ℂ) * z ^ (u.2.2.1 / 40) * F
      (y - u.2.2.2)).sum

/-- The label `x` passes the tests of the change `T`. -/
def MomentumChange.Hit (T : MomentumChange) (x : ℕ) : Prop := Nat.add T.v (Nat.land x T.la) = x ∧
  Nat.land (Nat.add x 4803839602528529) T.li = T.li

/-- **The change `T` is true**: its numbers are small, digits stay at most 14, and `D` times a label
is the sum of the terms. -/
structure MomentumChangeTrue (F : ℕ → ℂ) (z : ℂ) (T : MomentumChange) : Prop where
  pos : 1 ≤ T.D
  le : T.D ≤ 1023
  norm : (T.l.list.map fun u => u.2.1).sum ≤ 300
  bits : ∀ u ∈ T.l.list, u.2.2.1 % 40 = 0 ∧ u.2.2.1 ≤ 80
  good : ∀ x, DigitsLe x → T.Hit x → ∀ u ∈ T.l.list, DigitsLe (moveBase T.c0 x T.pm - u.2.2.2)
  val : ∀ x, DigitsLe x → T.Hit x → (T.D : ℂ) * F x = T.l.val F z (moveBase T.c0 x T.pm)

/-- **The labels of the zero sector have the value zero.** -/
def ZeroSectorTrue (F : ℕ → ℂ) (Z : ZeroSector) : Prop := ∀ x, DigitsLe x → inZeroSector x Z = true
    → F x = 0

/-- The terms of a relation: shift, constants, linear forms. -/
def TemplateTerms.list : TemplateTerms → List (ℕ × ℕ × ℕ × DigitForm × DigitForm)
  | .z => []
  | .c up a b p n l => (up, a, b, p, n) :: l.list

/-- The sum of the terms of a relation for the label `x`. -/
noncomputable def TemplateTerms.val (F : ℕ → ℂ) (z e : ℂ) (x : ℕ) (t : TemplateTerms) : ℂ :=
  (t.list.map fun u => (fieldValue z e (u.2.1 + DigitForm.value x u.2.2.2.1) - fieldValue z e
      (u.2.2.1 + DigitForm.value x u.2.2.2.2)) *
    F (x + u.1 - 72057594037927936)).sum

/-- The sum of the coefficients of `1`, `z` and `e` in a number with fields of 40 bits. -/
def coeffBudget (a : ℕ) : ℕ := fieldAt a 0 + fieldAt a 1 + fieldAt a 8

/-- **The relation `q` is true** for all labels of its host. -/
structure TemplateTrue (F : ℕ → ℂ) (z e : ℂ) (q : Template) : Prop where
  small : smallTemplate q.t = true
  budget : coeffBudget (templateBound q.t) ≤ 2500
  good : ∀ x, validSeed x = true → x / 2 ^ 56 = q.h → ∀ u ∈ q.t.list, DigitsLe (x +
      u.1 - 72057594037927936)
  val : ∀ x, validSeed x = true → x / 2 ^ 56 = q.h → q.t.val F z e x = 0

/-- **A row that passes the test is true.** -/
def CheckSourceSound : Prop := ∀ (F : ℕ → ℂ) (z e : ℂ) (T : ℕ → Template) (M : ℕ → MomentumChange)
    (Z : ℕ → ZeroSector),
  (∀ i, TemplateTrue F z e (T i)) → (∀ i, MomentumChangeTrue F z (M i)) →
      (∀ i, ZeroSectorTrue F (Z i)) →
  ∀ m : RelationSource, checkSource T M Z m = true →
    (m.r.list.map fun u => (u.1 * QED.Algebra.RowCert.ev z e u.2.1.pol) * F u.2.2.key).sum = 0

/-! ### The statements for the arithmetic -/

/-- A coefficient below `2 ^ 640`: all fields are at most `M`, and the powers of `z` at most `g`. -/
structure SmallFields (A M g : ℕ) : Prop where
  lt : A < 2 ^ 640
  le : ∀ k < 16, fieldAt A k ≤ M
  dg : ∀ k < 16, g < k % 8 → fieldAt A k = 0

/-- Contributions to the sums: place, positive part, negative part, bound. -/
abbrev Contributions := List (ℕ × ℕ × ℕ × ℕ)

/-- The sum of the positive parts at their places. -/
noncomputable def Contributions.p (L : Contributions) : ℕ := (List.map (fun u => atPlace u.2.1 u.1)
    L).sum
/-- The sum of the negative parts at their places. -/
noncomputable def Contributions.n (L : Contributions) : ℕ :=
    (List.map (fun u => atPlace u.2.2.1 u.1) L).sum
/-- All contributions are small, and the sum of the bounds is at most `S`. -/
def Contributions.Ok (L : Contributions) (S : ℕ) : Prop := (∀ u ∈ L, SmallFields u.2.1 u.2.2.2 7 ∧
    SmallFields u.2.2.1 u.2.2.2 7) ∧
  (List.map (fun u => u.2.2.2) L).sum ≤ S
/-- What the contributions stand for. -/
noncomputable def Contributions.val (F : ℕ → ℂ) (z e : ℂ) (K : ℕ) (L : Contributions) : ℂ :=
  (List.map (fun u => (fieldValue z e u.2.1 - fieldValue z e u.2.2.1) * F (key K u.1)) L).sum

/-- The rules for coefficients. -/
structure FieldArithmetic : Prop where
  zero : ∀ z e, SmallFields 0 0 0 ∧ fieldValue z e 0 = 0
  mono : ∀ A M g M' g', SmallFields A M g → M ≤ M' → g ≤ g' → SmallFields A M' g'
  add : ∀ z e A B M N g, SmallFields A M g → SmallFields B N g → M + N < 2 ^ 40 → SmallFields (A +
      B) (M + N) g ∧
    (∀ k < 16, fieldAt (A + B) k = fieldAt A k + fieldAt B k) ∧ fieldValue z e (A + B) = fieldValue
        z e A + fieldValue z e B
  mul : ∀ z e r A M g, SmallFields A M g → r * M < 2 ^ 40 → SmallFields (r * A) (r * M) g ∧
    (∀ k < 16, fieldAt (r * A) k = r * fieldAt A k) ∧ fieldValue z e (r * A) = r * fieldValue z e A
  shift : ∀ z e A M g c, SmallFields A M g → g + c ≤ 7 → SmallFields (Nat.shiftLeft A (40 * c)) M
      (g + c) ∧
    fieldValue z e (Nat.shiftLeft A (40 * c)) = z ^ c * fieldValue z e A
  div : ∀ z e D a M g, SmallFields (D * a) M g → 1 ≤ D → D ≤ 1023 → fieldsLt28 a = true →
      SmallFields a M g ∧ fieldValue z e (D * a) = D * fieldValue z e a
  mask : ∀ A, smallFields A = true → SmallFields A 4095 1
  /-- **Equal sums**: the contributions cancel at each place. -/
  bal : ∀ F z e K (L : Contributions) S, L.Ok S → S < 2 ^ 40 → L.p = L.n → L.val F z e K = 0

/-- The terms of a row. -/
def RowSound : Prop := ∀ (F : ℕ → ℂ) (z e : ℂ) (K : ℕ) (l : ShortTerms) (is s : ℕ) (f : ℕ → Bool),
    termNorm l ≤ 65535 →
  rowSum K l is s f = true → ∃ L : Contributions, L.Ok (termNorm l) ∧ (∀ u ∈ L, u.2.2.1 = 0) ∧
      f (s + L.p) = true ∧
    L.val F z e K = (l.list.map fun u => QED.Algebra.RowCert.ev z e u.1.pol * F u.2.key).sum

/-- The terms of the relation, after the changes of the momenta. -/
def WalkSound : Prop := ∀ (F : ℕ → ℂ) (z e : ℂ) (M : ℕ → MomentumChange) (Z : ℕ → ZeroSector),
    (∀ i, MomentumChangeTrue F z (M i)) → (∀ i, ZeroSectorTrue F (Z i)) →
  ∀ (K x be : ℕ) (t : TemplateTerms) (h : TermSteps) (P N : ℕ) (f : ℕ → ℕ → Bool), be ≤ 15 →
      smallTemplate t = true → coeffBudget (templateBound t) ≤ 2500 →
    (∀ u ∈ t.list, DigitsLe (x + u.1 - 72057594037927936)) → walk M Z K x be t h P N f = true →
      ∃ L : Contributions, L.Ok (15 * 2500 * 300 ^ 3) ∧ f (P + L.p) (N + L.n) = true ∧
          L.val F z e K = be * t.val F z e x

end QED.Algebra.RatCert.Replay

end
