/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.PartialSums

/-!
# The tests of rows whose stored value has a large block

The test of a function reads the block of the function out of a larger block. For this it needs the
number `2 ^ n`, where `n` is the length of the block in bits, and the kernel does not compute powers
above `2 ^ (2 ^ 24)`. If the larger block is the block itself, then the same can be tested without
this power: the two numbers are equal, and shifted by `n` bits to the right they are zero. The tests
here do this for the stored value of a row and leave everything else as it is. They have the same
results as the tests in `CutGroups.lean` and `PartialSums.lean`.

* `chosenInGroup_of_large`: the test of a file in a group of columns.
* `rowRest_of_large`: the test of a row without the products of its coefficients.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay

noncomputable section

/-- `blockInside`, and if `S` has the number of the block `B` from the row 0 on, without a power of
two of the length of the block. -/
def blockInsideLarge (S : DigitBlock) (r : ℕ) (B : DigitBlock) : Bool :=
  DigitBlock.rec (fun b z _ _ X => DigitBlock.rec (fun b' z' _ l2 x =>
    lazyAnd (lazyAnd (checkBlock S) (lazyAnd (Nat.beq b' b) (Nat.beq z' z)))
      (Bool.rec (Nat.beq (bitField X (Nat.mul (Nat.mul b z) r) (Nat.mul (Nat.mul b z) (twoPow l2)))
        x) true (lazyAnd (Nat.beq r 0) (lazyAnd (Nat.beq X x)
          (Nat.beq (Nat.shiftRight X (Nat.mul (Nat.mul b z) (twoPow l2))) 0))))) B) S

/-- `functionInsideNamed` with `blockInsideLarge`. -/
def functionInsideLarge (V : StoredValue) (p : ℕ) (S : DigitBlock) (r : ℕ) : Bool :=
  withBlock V.B (shortField V.x p (nat_lit 448)) (fun b => lazyAnd (blockInsideLarge S r b)
    (DigitBlock.rec (fun _ _ _ l2 _ =>
      Nat.ble (Nat.add (firstRowNamed V p) (rowCountNamed V p)) (twoPow l2)) b)) false

/-- `lanesBoundedCut` with `functionInsideLarge`. -/
def lanesBoundedLarge (F : ℕ → Factor) (V : StoredValue) (c : DigitClass) (G : ℕ) (b : Bool)
    (l : StoredLanes) : Bool :=
  StoredLanes.rec true (fun _ p S r f _ s => lazyAnd (lazyAnd (functionInsideLarge V p S r)
    (lazyAnd (Bool.rec
      (Nat.ble (functionDigitsCut V c p S r) (blockDigitsBias c S (rowCountNamed V p)))
      (Nat.ble (blockDigitsBias c S (rowCountNamed V p)) (functionDigitsCut V c p S r)) b)
      (lazyAnd (checkCofactor F c f) (boundsLe G (Nat.add (blockDigitsBounds S (rowCountNamed V p))
        (cofactorBounds F f)))))) s) l

/-- `checkCutInGroup` with `lanesBoundedLarge`. -/
def checkLargeInGroup (F : ℕ → Factor) (P : ℕ → PackParams) (g : ℕ) (t : StoredLabel) : Bool :=
  StoredLabel.rec (fun L V l => lazyAnd (smallLabelFast (P g) g L) <|
    StoredGroups.rec true (fun g' c p n _ s => Bool.rec s (lazyAnd (lazyAnd (checkClass (P g) c)
      (lazyAnd (lazyAnd (Nat.ble (Nat.succ (lanesEnd p)) (P g).ts)
        (Nat.ble (Nat.succ (lanesEnd n)) (P g).ts))
      (lazyAnd (lazyAnd (lanesBoundedLarge F V c (storedLimits (P g)) true p)
        (lanesBoundedLarge F V c (storedLimits (P g)) false n))
      (Nat.beq (Nat.add (lanesValueCut V c (C (P g)) true p)
          (withGroupValueFast L g false (fun v => v) (nat_lit 0)))
        (Nat.add (lanesValueCut V c (C (P g)) false n)
          (withGroupValueFast L g true (fun v => v) (nat_lit 0))))))) s) (Nat.beq g' g)) l) t

/-- `cutInGroup` with `checkLargeInGroup` for the stored values of the rows. -/
def largeInGroup (F F₂ : ℕ → Factor) (p : ℕ → PackParams) (S : ItemTree StoredLabel)
    (choice : ℕ → Choice) (R : List ChosenRow) (N : ℕ → ℕ) (g : ℕ) : Bool :=
  lazyAnd (Nat.beq (Nat.add (chosenSum (labelPassesCut F p g) S (choice g)) (chosenTerms g R))
      (N g))
    (List.rec true (fun R _ s => lazyAnd (lazyAnd (checkLargeInGroup F p g R.row.sum)
      (cutRowHolds F₂ (p g) g R)) s) R)

/-- `rowRest` with `checkLargeInGroup` for the stored value of the row. -/
def rowRestLarge (F F₂ : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (R : ChosenRow) (n X Y : ℕ) :
    Bool :=
  lazyAnd (Nat.beq (chosenSum (termOccurs g) R.terms (R.choice g)) n) <|
  lazyAnd (checkLargeInGroup F p g R.row.sum) <|
  lazyAnd (lazyAnd (lazyAnd (checkClass (p g) (R.row.cls g)) (Nat.ble R.row.bits (p g).w))
    (lazyAnd (Nat.ble R.row.lengthZ (p g).nz)
      (lazyAnd (Nat.ble (Nat.add (p g).zm (Nat.pred R.row.lengthZ)) (p g).nz)
        (Nat.ble (Nat.add (p g).em (Nat.pred R.row.lengthE)) (p g).nh)))) <|
  lazyAnd (factorFits F₂ (p g) (R.row.cls g) R.row (R.row.factor g)) <|
  Nat.beq (Nat.add X (productFast R.row.sum.L g false (cofactorValue (R.row.factor g)) 0))
    (Nat.add Y (productFast R.row.sum.L g true (cofactorValue (R.row.factor g)) 0))

/-- The two tests of a block in a larger block have the same result. -/
theorem blockInsideLarge_eq (S : DigitBlock) (r : ℕ) (B : DigitBlock) :
    blockInsideLarge S r B = blockInside S r B := by
  obtain ⟨b, z, l1, l, X⟩ := S
  obtain ⟨b', z', l1', l2, x⟩ := B
  refine congrArg (lazyAnd _) ?_
  cases h : lazyAnd (Nat.beq r 0) (lazyAnd (Nat.beq X x)
    (Nat.beq (Nat.shiftRight X (Nat.mul (Nat.mul b z) (twoPow l2))) 0)) with
  | false => rfl
  | true =>
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    refine (Nat.beq_eq.mpr ?_).symm
    replace h : X >>> (Nat.mul (Nat.mul b z) (twoPow l2)) = 0 := h
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)] at h
    change X >>> (b * z * 0) % 2 ^ (Nat.mul (Nat.mul b z) (twoPow l2)) = X
    rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.mod_eq_of_lt h]

/-- The two tests of the bounds of the lanes have the same result. -/
theorem lanesBoundedLarge_eq (F : ℕ → Factor) (V : StoredValue) (c : DigitClass) (G : ℕ)
    (b : Bool) (l : StoredLanes) :
    lanesBoundedLarge F V c G b l = lanesBoundedCut F V c G b l := by
  have h (p : ℕ) (S : DigitBlock) (r : ℕ) :
      functionInsideLarge V p S r = functionInsideNamed V p S r := by
    simp only [functionInsideLarge, functionInsideNamed, blockInsideLarge_eq]
  simp only [lanesBoundedLarge, lanesBoundedCut, h]

/-- The two tests of a stored value in a group have the same result. -/
theorem checkLargeInGroup_eq (F : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (s : StoredLabel) :
    checkLargeInGroup F p g s = checkCutInGroup F p g s := by
  simp only [checkLargeInGroup, checkCutInGroup, lanesBoundedLarge_eq]

/-- **A file that passes `largeInGroup` passes the test of the group.** -/
theorem chosenInGroup_of_large {F F₂ : ℕ → Factor} {p : ℕ → PackParams} {G n g : ℕ} {T : ℕ → ℕ}
    {S : List (List StoredLabel)} {rows : List (List InsertedRow)} {tree : ItemTree StoredLabel}
    {choice : ℕ → Choice} {R : List ChosenRow} {N : ℕ → ℕ} (h : ChosenTest G S rows tree R N)
    (hshape : every (insertedShape G T n) rows = true)
    (hg : largeInGroup F F₂ p tree choice R N g = true) :
    chosenInGroup F F₂ p tree choice R N g = true := by
  refine chosenInGroup_of_cut h hshape ?_
  simpa only [largeInGroup, cutInGroup, checkLargeInGroup_eq] using hg

/-- **The test of a row without the products of its coefficients** from `rowRestLarge`. -/
theorem rowRest_of_large {F F₂ : ℕ → Factor} {p : ℕ → PackParams} {g n X Y : ℕ} {R : ChosenRow}
    (h : rowRestLarge F F₂ p g R n X Y = true) : rowRest F F₂ p g R n X Y = true := by
  rwa [rowRestLarge, checkLargeInGroup_eq] at h

end

end QED.FourLoop.GroupV.Path

end
