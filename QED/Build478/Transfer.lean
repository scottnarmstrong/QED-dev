/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Records
public import QED.FourLoop.GroupV.Path.FormC.CompareCodes
public import QED.FourLoop.GroupV.Path.FormC.ReadNumerators
import QED.Algebra.RatCert.ReplaySound

/-!
# Exact transfer between stored representations

The test compares columns, factor multisets and numerator residues at a depth
covering both numerators.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FastB

open FormC Filter Polynomial
open QED.Algebra.RatCert.Replay
open QED.Algebra.RowCert (Pol2 co py)

noncomputable section

/-- A property through (n) follows from its checks below (n) and at (n). -/
theorem chartStep {p : Nat → Prop} {n : Nat} (h : ∀ i < n, p i) (hn : p n) :
    ∀ i < n + 1, p i := by
  intro i hi
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | he
  · exact h i hlt
  · subst i
    exact hn

/-- There is no factor index less than zero. -/
theorem chartZero (p : Nat → Prop) : ∀ i < 0, p i := fun i h => (Nat.not_lt_zero i h).elim

/-- The number of dimension rows in the numerator. -/
def numRows : Num → ℕ
  | .one => 1
  | .slot v i => shortField v.x i 480
  | .box _ _ rows => rows

private theorem block_co_zero (b : DigitBlock) (o a i j : ℕ) (h : a ≤ j) :
    co (b.pol o a) i j = 0 := by
  rw [DigitBlock.pol, QED.Algebra.RatCert.co_ofDigits]
  simp [Nat.not_lt_of_ge h]

private theorem num_co_zero (n : Num) (i j : ℕ) (h : numRows n ≤ j) :
    co n.pol i j = 0 := by
  cases n with
  | one =>
    have hn : j ≠ 0 := by
      intro e
      subst j
      simp [numRows] at h
    simp [Num.pol, co, coeff_one, hn]
  | slot v p =>
    change shortField v.x p 480 ≤ j at h
    unfold Num.pol StoredValue.num
    rw [withBlock_map (fun b => b.pol (shortField v.x p 464) (shortField v.x p 480))
      (0 : Pol2) (fun p => co p i j)]
    have hb (b : DigitBlock) :
        co (b.pol (shortField v.x p 464) (shortField v.x p 480)) i j = 0 :=
      block_co_zero b _ _ _ _ h
    generalize hv : v.B = blocks
    generalize shortField v.x p 448 = k
    clear hv
    induction blocks generalizing k with
    | z => simp [withBlock, co]
    | c b bs ih =>
      cases k with
      | zero => exact hb b
      | succ k => exact ih k
  | box b o a => exact block_co_zero b o a i j h

private theorem exact_num {g : Grid} {a b : Num} (ha : numRows a ≤ g.q)
    (hb : numRows b ≤ g.q) (test : g.equal (a.read g) (b.read g) = true) :
    a.pol = b.pol := by
  have hd := X_pow_dvd_iff.mp (P4.equal_sound (P1.num_reads g a) (P1.num_reads g b) test)
  apply Polynomial.ext fun j => Polynomial.ext fun i => ?_
  change co a.pol i j = co b.pol i j
  by_cases hj : j < g.q
  · have hh := hd j hj
    rw [coeff_sub, sub_eq_zero] at hh
    exact congrArg (fun t : ℤ[X] => t.coeff i) hh
  · rw [num_co_zero _ _ _ (ha.trans (Nat.le_of_not_gt hj)),
      num_co_zero _ _ _ (hb.trans (Nat.le_of_not_gt hj))]

/-- The stored term at a given slot and chart. -/
def slotTerm (c : ℕ → ℕ) (v : StoredValue) (i : ℕ) : Term :=
  let x := columnAndPowers v.x i
  ⟨x % 2 ^ 64, .slot v i, unit.times (fromWord c (functionInteger v.x i) (x / 2 ^ 64))⟩

/-- Two slots have the same key, denominator and numerator. -/
def sameSlot (a b : Term) (g : Grid) : Bool :=
  a.key == b.key && a.den.fits unit b.den && numRows a.num ≤ g.q && numRows b.num ≤ g.q &&
    g.equal (a.num.read g) (b.num.read g)

private theorem sameSlot_value (A : Bank) {a b : Term} {g : Grid}
    (h : sameSlot a b g = true) : a.val A = b.val A := by
  simp only [sameSlot, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
  obtain ⟨hk, hd, ha, hb, hn⟩ := h
  have hden : a.den.pol A = b.den.pol A := by
    simpa [unit, Den.pol] using fits_pol A hd
  funext d z
  change (atDZ a.num.pol d z / atDZ (a.den.pol A) d z) * integral a.key d z =
    (atDZ b.num.pol d z / atDZ (b.den.pol A) d z) * integral b.key d z
  rw [exact_num ha hb hn, hk, hden]

/-- Two stored values give equal terms in every slot of their respective charts. -/
def sameStored (c c' : ℕ → ℕ) (v w : StoredValue) (grids : List Grid) : Bool :=
  v.n == w.n && grids.length == v.n &&
    (List.range v.n).all fun i =>
      sameSlot (slotTerm c v i) (slotTerm c' w i) (grids[i]?.getD default)

/-- A passed comparison transfers a stored value proof to the other representation. -/
theorem transferValue {A : Bank} {F F' : ℕ → Factor} {c c' : ℕ → ℕ}
    {v w : StoredValue} {xs : List Grid} {l : Filter ℝ} {k : ℕ}
    (hc : Chart A F c) (hc' : Chart A F' c')
    (he : sameStored c c' v w xs = true) (hv : HasValue l F k v) :
    HasValue l F' k w := by
  simp only [sameStored, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
  obtain ⟨⟨hs, _⟩, ht⟩ := he
  have hr (d z : ℝ) : value A (record c unit v) d z = value A (record c' unit w) d z := by
    simp only [value, sumFn, record, List.map_map]
    rw [← hs]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact congrFun (congrFun (sameSlot_value A (ht i hi)) d) z
  have heq (d z : ℝ) : storedValueAt F v d z = storedValueAt F' w d z := by
    simpa [value_record hc, value_record hc', unit, Den.pol, atDZ] using hr d z
  exact hv.mono fun d z h => by simpa only [heq d z] using h

/-- A checked position of a list has its stated value. -/
theorem fromPosition {F : Nat → Factor} {l : Filter ℝ} {D : List (Nat × StoredValue)}
    {i : Nat} {k : Nat} {v : StoredValue} (hi : D[i]? = some (k, v))
    (hd : ∀ x ∈ D, HasValue l F x.1 x.2) : HasValue l F k v :=
  hd (k, v) (List.mem_of_getElem? hi)

/-- A sector can take its inputs from covered positions of lists with proved values. -/
theorem linkedResult {F : Nat → Factor} {l : Filter ℝ} {t : Nat → Template}
    {m : Nat → MomentumChange} {q : Nat → ZeroSector} {O I : List (Nat × StoredValue)}
    (hr : SectorResult F t m q O I) (hl : PathAssumptions l F t m q)
    (D : List (List (Nat × StoredValue))) (p : List (Nat × Nat))
    (hp : I.map some = p.map fun i => (D[i.1]?.getD [])[i.2]?)
    (hd : ∀ X ∈ D, ∀ x ∈ X, HasValue l F x.1 x.2) :
    ∀ x ∈ O, HasValue l F x.1 x.2 := by
  refine hr l hl fun y hy => ?_
  have h := List.mem_map_of_mem (f := some) hy
  rw [hp] at h
  obtain ⟨i, _, hi⟩ := List.mem_map.1 h
  rcases he : D[i.1]? with _ | X
  · simp [he] at hi
  · rw [he, Option.getD_some] at hi
    exact hd X (List.mem_of_getElem? he) y (List.mem_of_getElem? hi)

/-- A proof of values for the first list extends the proofs for the tail. -/
theorem prependList {F : Nat → Factor} {l : Filter ℝ} {X : List (Nat × StoredValue)}
    {D : List (List (Nat × StoredValue))} (h : ∀ x ∈ X, HasValue l F x.1 x.2)
    (hs : ∀ Y ∈ D, ∀ x ∈ Y, HasValue l F x.1 x.2) :
    ∀ Y ∈ X :: D, ∀ x ∈ Y, HasValue l F x.1 x.2 :=
  List.forall_mem_cons.2 ⟨h, hs⟩

/-- A stored value at the four-dimensional path also gives the insertion interface. -/
theorem knownOutput {A : Bank} {F : ℕ → Factor} {c : ℕ → ℕ} {k : ℕ} {v : StoredValue}
    (hc : Chart A F c) (h : HasValue QED.FourLoop.SetThree.Num.toFour F k v) :
    Known A k (record c unit v) :=
  known_of_value hc h

end
end QED.FourLoop.GroupV.Path.FastB
end
