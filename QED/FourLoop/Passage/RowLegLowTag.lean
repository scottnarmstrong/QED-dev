/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowTableTag
import Mathlib.Tactic.Ring

/-!
# The tests of the first coefficients for large systems

`lowTest` compares the first coefficients of the row with given numbers. It is the main part of
`headCode`, the test at a singular point, and of `Block.startTest`, the test at infinity. Here the
same tests are written with addends as in `RowLegTag`, so that the kernel does not meet many
different integers with the same lowest `64` bits. No proof uses anything about the addends.

If the kernel distinguishes the cases of an integer, it meets the numeral without an addend. Hence
the new tests do not compute with integers, but with pairs `p`, `n` of natural numbers, which stand
for `p - n`.

* `lowTestT_eq`, `headCodeT_eq`, `Block.startTestT_eq`: the new tests are equal to the old ones, for
  all arguments;
* `headCode_of_tag`, `startTest_of_tag`: the old test is true if the new one is.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)
open QED.FourLoop.Passage.Packed (withMap withOrdsT withOrdsT_eq)

noncomputable section

/-! ### The components -/

/-- The numbers `a` and `b` have the same remainder modulo `M`. They have the addend `τ`. -/
def eqModT (τ M a b : ℕ) : Bool :=
  bindT τ a fun a => bindT τ b fun b => Nat.beq (Nat.mod a M) (Nat.mod b M)

theorem eqModT_eq {M a b : ℕ} (τ : ℕ) {z : ℤ} (hz : z = (a : ℤ) - b) :
    Nat.beq (Nat.mod (Int.natAbs z) M) 0 = eqModT τ M a b := by
  rw [Bool.eq_iff_iff, eqModT, bindT_eq, bindT_eq, Nat.beq_eq, Nat.beq_eq]
  change z.natAbs % M = 0 ↔ a % M = b % M
  rw [← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd, hz]
  exact (Nat.modEq_iff_dvd (n := M) (a := b) (b := a)).symm.trans ⟨Eq.symm, Eq.symm⟩

/-- `hornK` for pairs. The step with the number `i` has the addend `τ + i`. -/
def hornT (τ B m : ℕ) (l : List ℤ) : ℕ → (ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → ℕ → Bool) → Bool) (fun _ c => c 0 0)
    (fun a _ ih i c => and (Nat.ble (Int.natAbs a) m) (ih (Nat.succ i) fun p n =>
      Int.rec (motive := fun _ => Bool)
        (fun k => bindT (Nat.add τ i) (Nat.add k (Nat.mul B p)) fun p =>
          bindT (Nat.add τ i) (Nat.mul B n) fun n => c p n)
        (fun k => bindT (Nat.add τ i) (Nat.mul B p) fun p =>
          bindT (Nat.add τ i) (Nat.add (Nat.succ k) (Nat.mul B n)) fun n => c p n) a)) l

theorem hornT_eq (τ B m : ℕ) : ∀ (l : List ℤ) (i : ℕ) (c : ℤ → Bool),
    hornT τ B m l i (fun p n => c ((p : ℤ) - n)) = hornK (Int.ofNat B) m l c
  | [], _, _ => rfl
  | a :: l, i, c => by
    have h1 (d : ℕ → ℕ → Bool) : hornT τ B m (a :: l) i d = and (Nat.ble (Int.natAbs a) m)
        (hornT τ B m l (Nat.succ i) fun p n => Int.rec (motive := fun _ => Bool)
          (fun k => bindT (Nat.add τ i) (Nat.add k (Nat.mul B p)) fun p =>
            bindT (Nat.add τ i) (Nat.mul B n) fun n => d p n)
          (fun k => bindT (Nat.add τ i) (Nat.mul B p) fun p =>
            bindT (Nat.add τ i) (Nat.add (Nat.succ k) (Nat.mul B n)) fun n => d p n) a) := rfl
    have h2 : hornK (Int.ofNat B) m (a :: l) c = bindZ a (fun a => and (Nat.ble (Int.natAbs a) m)
        (hornK (Int.ofNat B) m l fun h => bindZ (Int.add a (Int.mul (Int.ofNat B) h)) c)) := rfl
    rw [h1, h2, bindZ_eq, ← hornT_eq τ B m l (Nat.succ i)]
    refine congrArg (fun f => and _ (hornT τ B m l _ f)) (funext fun p => funext fun n => ?_)
    rw [bindZ_eq]
    cases a with
    | ofNat k =>
      simp only [bindT_eq]
      refine congrArg c ?_
      change ((k + B * p : ℕ) : ℤ) - (B * n : ℕ) = (k : ℤ) + (B : ℤ) * (p - n)
      push_cast; ring
    | negSucc k =>
      simp only [bindT_eq]
      refine congrArg c ?_
      change ((B * p : ℕ) : ℤ) - (k + 1 + B * n : ℕ) = Int.negSucc k + (B : ℤ) * (p - n)
      rw [Int.negSucc_eq]; push_cast; ring

/-- `lowComp` with the addend `τ`. -/
def lowCompT (τ B m low : ℕ) (us : List ℕ) (E l : List ℤ) : Bool :=
  convT us E 0 0 0 0 fun p n s t => hornT τ B m l 0 fun h h' =>
    eqModT τ (Nat.pow B l.length) (Nat.add (Nat.add p (Nat.mul low t)) h')
      (Nat.add (Nat.add n (Nat.mul low s)) h)

theorem lowCompT_eq (τ B m low : ℕ) (us : List ℕ) (E l : List ℤ) :
    lowCompT τ B m low us E l = lowComp B m low us E l := by
  unfold lowCompT lowComp
  simp only [convT_eq]
  refine congrArg (conv us E 0 0 0 0) ?_
  funext p n s t
  rw [← hornT_eq τ B m l 0]
  refine congrArg (hornT τ B m l 0) (funext fun h => funext fun h' => ?_)
  rw [bindZ_eq]
  refine (eqModT_eq τ ?_).symm
  change ((p + low * t : ℕ) : ℤ) - (n + low * s : ℕ) - (h - h') =
    ((p + low * t + h' : ℕ) : ℤ) - (n + low * s + h : ℕ)
  push_cast; ring

/-- `lowCol`, where the entries of the column `j` have the addend `j + 1` and the component for the
power `t` of the logarithm and the order `b` has the addend `4096 * j + 128 * t + b + 1`. -/
def lowColT (B m low D T : ℕ) (Y : List ℕ) (U : ITree Vals) (tgt : ℕ → ℕ → ℕ → List ℤ) (j : ℕ)
    (c : Col) : Bool :=
  Fn.rec (fun a q _ o V => evsT (Nat.succ j) (dropL (Nat.sub (Nat.add D a) q) Y) c.e fun E =>
    allBelow (fun t => allBelow (fun b =>
      lowCompT (Nat.succ (Nat.add (Nat.add (Nat.mul j 4096) (Nat.mul t 128)) b)) B m low
        (dropL b (logOf t V).1) E (tgt j t b)) o) T) (U.get j)

theorem lowColT_eq (B m low D T : ℕ) (Y : List ℕ) (U : ITree Vals) (tgt : ℕ → ℕ → ℕ → List ℤ)
    (j : ℕ) (c : Col) : lowColT B m low D T Y U tgt j c = lowCol B m low D T Y U tgt j c := by
  unfold lowColT lowCol
  simp only [evsT_eq, lowCompT_eq]

/-- The tests of all columns. -/
def lowColsT (B m low D T : ℕ) (Y : List ℕ) (U : ITree Vals) (tgt : ℕ → ℕ → ℕ → List ℤ)
    (S : List Col) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih j =>
    and (lowColT B m low D T Y U tgt j c) (ih (Nat.succ j))) S

theorem lowColsT_eq (B m low D T : ℕ) (Y : List ℕ) (U : ITree Vals) (tgt : ℕ → ℕ → ℕ → List ℤ) :
    ∀ (S : List Col) (j : ℕ), lowColsT B m low D T Y U tgt S j = lowCols B m low D T Y U tgt S j
  | [], _ => rfl
  | c :: S, j => congrArg₂ and (lowColT_eq B m low D T Y U tgt j c)
      (lowColsT_eq B m low D T Y U tgt S _)

/-! ### The tests -/

/-- `lowTest` with these parts. -/
def lowTestT (S : List Col) (L : LegData) (m₁ y : ℕ) (g : ℕ → ℕ) (tgt : ℕ → ℕ → ℕ → List ℤ) :
    Bool :=
  bindN (Nat.mul (Nat.pow 2 L.v) (Nat.mul y m₁)) fun m => bindN (Nat.pow 2 L.w) fun B =>
  and (and (Nat.ble L.v L.w) (Nat.blt (Nat.mul 2 m) B))
    (withPieces L.w L.σ 0 0 fun ps low =>
      bindN (digSum L.w (fun _ => Nat.pred (Nat.pow 2 L.v)) L.M) fun lim =>
      and (Nat.beq (Nat.land low lim) low) (withFun g (Nat.succ L.D) 0 fun Y =>
        withWideT ps L.es.length L.U fun W => treeK [] lim W fun U =>
          lowColsT B m low L.D L.es.length Y U tgt S 0))

theorem lowTestT_eq (S : List Col) (L : LegData) (m₁ y : ℕ) (g : ℕ → ℕ)
    (tgt : ℕ → ℕ → ℕ → List ℤ) : lowTestT S L m₁ y g tgt = lowTest S L m₁ y g tgt := by
  unfold lowTestT lowTest
  simp only [withWideT_eq, lowColsT_eq]

/-- `Block.startTest` with these parts. -/
def Block.startTestT (B : Block) (S : List Col) (m₁ : ℕ) (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ)
    (v : ℤ) : Bool :=
  bindN (Nat.mul B.L.R (Nat.pow 2 B.L.w)) fun X =>
  lowTestT S B.L m₁ (Nat.pow (Nat.max B.L.R B.L.Q) B.L.D)
    (fun k => Nat.mul (Nat.pow X (Nat.sub B.L.D k)) (Nat.pow B.L.Q k)) (B.firsts dec j₀ m v)

theorem Block.startTestT_eq (B : Block) (S : List Col) (m₁ : ℕ) (dec : ℕ → ℕ → ℕ × ℕ) (j₀ m : ℕ)
    (v : ℤ) : B.startTestT S m₁ dec j₀ m v = B.startTest S m₁ dec j₀ m v := by
  unfold startTestT startTest
  simp only [lowTestT_eq]

/-- `Block.headTest` with these parts. -/
def Block.headTestT (B : Block) (N : ℕ) (S : List Col) (m₁ : ℕ) (T : Tab) (n r : ℕ) : Bool :=
  bindN (Nat.mul (Nat.pow 2 B.P) (Nat.pow B.L.Q (Nat.add B.L.D B.a))) fun f =>
  bindN (Nat.mul n (Nat.pow B.L.R B.a)) fun g =>
  bindN (Nat.add B.L.C (Nat.mul B.L.R (Nat.pow 2 B.L.w))) fun X =>
  and (allBelow (fun j => allBelow (fun t => allBelow (fun b =>
      headE B.L.R B.a f g (T.at (Nat.add r t) j b)) (B.L.U.get j).o) B.L.es.length) N)
    (lowTestT S B.L m₁ (Nat.pow (Nat.max (Nat.add B.L.C B.L.R) B.L.Q) B.L.D)
      (fun k => Nat.mul (Nat.pow X k) (Nat.pow B.L.Q (Nat.sub B.L.D k)))
      fun j t b => headL B.L.R B.a f g (T.at (Nat.add r t) j b))

theorem Block.headTestT_eq (B : Block) (N : ℕ) (S : List Col) (m₁ : ℕ) (T : Tab) (n r : ℕ) :
    B.headTestT N S m₁ T n r = B.headTest N S m₁ T n r := by
  unfold headTestT headTest
  simp only [lowTestT_eq]

/-- `headTests` with these parts. -/
def headTestsT (N : ℕ) (S : List Col) (m₁ : ℕ) (T : Tab) (n : ℕ) (Bs : List Block) : ℕ → Bool :=
  List.rec (fun _ => true) (fun B _ ih r =>
    and (B.headTestT N S m₁ T n r) (ih (Nat.add r B.L.es.length))) Bs

theorem headTestsT_eq (N : ℕ) (S : List Col) (m₁ : ℕ) (T : Tab) (n : ℕ) :
    ∀ (Bs : List Block) (r : ℕ), headTestsT N S m₁ T n Bs r = headTests N S m₁ T n Bs r
  | [], _ => rfl
  | B :: Bs, r => congrArg₂ and (B.headTestT_eq N S m₁ T n r) (headTestsT_eq N S m₁ T n Bs _)

/-- `headCode` with these parts. -/
def headCodeT (O : ℕ) (X : List ℕ) (v k : ℕ) (Y : List (ℕ × ℕ)) (N m₁ n : ℕ) (Bs : List Block)
    (r : ℕ) : Bool :=
  withColsT O X fun S => bindN (Nat.pow 2 v) fun A => bindN (Nat.pow 2 (Nat.pred v)) fun H =>
    withMap (fun y => withOrdsT v A H k y.1 y.2) Y fun T => headTestsT N S m₁ T n Bs r

theorem headCodeT_eq (O : ℕ) (X : List ℕ) (v k : ℕ) (Y : List (ℕ × ℕ)) (N m₁ n : ℕ)
    (Bs : List Block) (r : ℕ) :
    headCodeT O X v k Y N m₁ n Bs r = headCode O X v k Y N m₁ n Bs r := by
  unfold headCodeT headCode
  simp only [withColsT_eq, withOrdsT_eq, headTestsT_eq]

/-- **The test at a singular point** follows from the new test. -/
theorem headCode_of_tag {O v k N m₁ n r : ℕ} {X : List ℕ} {Y : List (ℕ × ℕ)} {Bs : List Block}
    (h : headCodeT O X v k Y N m₁ n Bs r = true) : headCode O X v k Y N m₁ n Bs r = true :=
  (headCodeT_eq O X v k Y N m₁ n Bs r).symm.trans h

/-- **The test at infinity** follows from the new test. -/
theorem startTest_of_tag {B : Block} {cs : List ℕ} {m₁ : ℕ} {dec : ℕ → ℕ → ℕ × ℕ} {j₀ m : ℕ}
    {v : ℤ} (h : withColsT 1 cs (fun S => B.startTestT S m₁ dec j₀ m v) = true) :
    withCols 1 cs (fun S => B.startTest S m₁ dec j₀ m v) = true := by
  rw [withColsT_eq, withCols_eq] at h
  rw [withCols_eq]
  rwa [Block.startTestT_eq] at h

end

end QED.FourLoop.Passage.Leg
