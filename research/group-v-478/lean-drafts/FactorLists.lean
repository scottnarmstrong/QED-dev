/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FactorTables
public import QED.FourLoop.GroupV.Path.ValueTree

/-!
# Lists of factors that change from sector to sector

The denominators in a sector are products of powers of at most 64 factors. All factors are in one
table `A`; a sector has a list of 64 of them, given by the 64 numbers in the table. A stored value
that is proved over the list of one sector is used over the list of another sector.

* `avoidsPlaces`: a finite test that the powers in a stored value avoid the places of a mask.
* `agreeOutside`: a finite test that two lists have the same factors outside the places of a mask.
* `checkFactors_of_table`: one test of the table shows that no factor of a list is zero.
* `HaveValues.of_list`: stored values over one list are stored values over the other list.
* `HaveValues.select`: some leaves of a tree of stored values, as a new tree.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert.Replay

/-! ### The tests -/

/-- The powers in the denominators of a stored value avoid the places where the mask has the digit
31. The mask has five bits for each of the 64 places. -/
noncomputable def avoidsPlaces (mask : ℕ) (V : StoredValue) : Bool :=
  Nat.beq (Nat.land V.x (copies (Nat.shiftLeft mask (nat_lit 64)) (nat_lit 512) V.n)) (nat_lit 0)

/-- The test `avoidsPlaces` for all leaves of a tree. -/
noncomputable def ValueTree.avoidsPlaces (mask : ℕ) (T : ValueTree) : Bool :=
  ValueTree.rec (fun v => Path.avoidsPlaces mask v.2) (fun _ _ a b => lazyAnd a b) T

/-- The number at the place `i` of a list of numbers with eight bits each. -/
noncomputable def listNumber (c i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight c (Nat.mul (nat_lit 8) i)) (nat_lit 256)

/-- `F` is the list of the 64 factors of the table `A` with the numbers in `c`. -/
def IsListOf (A : ℕ → Factor) (c : ℕ) (F : ℕ → Factor) : Prop :=
  ∀ i < 64, F i = A (listNumber c i)

/-- Two lists of numbers agree at all places where the mask does not have the digit 31. -/
noncomputable def agreeOutside (mask c c' : ℕ) : Bool :=
  Nat.rec true (fun i s => lazyAnd (Bool.or (Nat.beq (listNumber c i) (listNumber c' i))
    (Nat.beq (factorPower mask i) (nat_lit 31))) s) (nat_lit 64)

/-- All 64 numbers of a list are below `n`. -/
noncomputable def numbersBelow (n c : ℕ) : Bool :=
  Nat.rec true (fun i s => lazyAnd (Nat.blt (listNumber c i) n) s) (nat_lit 64)

/-! ### The change of the list -/

/-- Each bit within a repeated block is the corresponding bit of the original block. -/
private theorem testBit_copies {x w n a j : ℕ} (hx : x < 2 ^ w) (ha : a < n) (hj : j < w) :
    (copies x w n).testBit (w * a + j) = x.testBit j := by
  induction n generalizing a with
  | zero => exact (Nat.not_lt_zero _ ha).elim
  | succ n ih =>
    have hs : copies x w (n + 1) = 2 ^ w * copies x w n + x := by
      rw [repEq x w (n + 1) hx, repEq x w n hx, Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.mul_zero, pow_zero, Nat.mul_one, Nat.mul_succ, pow_add]
      simp only [Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]
    rw [hs, Nat.testBit_two_pow_mul_add _ hx]
    cases a with
    | zero => simp [hj]
    | succ a =>
      have hi : w * (a + 1) + j = (w * a + j) + w := by rw [Nat.mul_succ]; ac_rfl
      rw [hi, ite_eq_right (by omega), Nat.add_sub_cancel]
      exact ih (Nat.lt_of_succ_lt_succ ha)

/-- The conjunction of a finite sequence of tests holds exactly when each test holds. -/
private theorem all_true_iff (p : ℕ → Bool) (n : ℕ) :
    Nat.rec true (fun i s => lazyAnd (p i) s) n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    change lazyAnd (p n) (Nat.rec true (fun i s => lazyAnd (p i) s) n) = true ↔ _
    rw [lazyAnd_eq, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

/-- The meaning of the test `avoidsPlaces`. -/
theorem and_eq_zero_of_avoidsPlaces {mask : ℕ} (hm : mask < 2 ^ 320) {V : StoredValue}
    (h : avoidsPlaces mask V = true) :
    ∀ a < V.n, (columnAndPowers V.x a / 2 ^ 64) &&& mask = 0 := by
  change Nat.beq (V.x &&& copies (mask <<< 64) 512 V.n) 0 = true at h
  have hfit : mask <<< 64 < 2 ^ 512 := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos 64)).trans (by decide +kernel)
  intro a ha
  apply Nat.eq_of_testBit_eq
  intro j
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 384 := ⟨384, rfl⟩
  have hc : columnAndPowers V.x a = (V.x >>> (512 * a)) % 2 ^ w := by
    unfold columnAndPowers
    rw [show nat_lit 384 = w from hw.symm]
    rfl
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two_pow, hc, Nat.testBit_mod_two_pow]
  by_cases hj : j + 64 < w
  · rw [decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight]
    have hmask : (copies (mask <<< 64) 512 V.n).testBit (512 * a + (j + 64)) =
        mask.testBit j := by
      rw [testBit_copies hfit ha (by omega), Nat.testBit_shiftLeft]
      simp
    have hx := congrArg (fun x : ℕ => x.testBit (512 * a + (j + 64))) (Nat.eq_of_beq_eq_true h)
    rw [Nat.testBit_and, hmask, Nat.zero_testBit] at hx
    exact hx
  · simp only [decide_eq_false hj, Bool.false_and]

/-- Two lists from the same table have the same factors outside the places of the mask. -/
theorem eq_or_eq_of_agreeOutside {A F F' : ℕ → Factor} {c c' mask : ℕ} (hF : IsListOf A c F)
    (hF' : IsListOf A c' F') (h : agreeOutside mask c c' = true) :
    ∀ i < 64, factorPower mask i = 31 ∨ F i = F' i := by
  intro i hi
  have htest := (all_true_iff (fun j => Bool.or (Nat.beq (listNumber c j) (listNumber c' j))
    (Nat.beq (factorPower mask j) 31)) 64).1 h i hi
  rw [Bool.or_eq_true] at htest
  rcases htest with heq | hmask
  · exact .inr (by rw [hF i hi, hF' i hi, Nat.eq_of_beq_eq_true heq])
  · exact .inl (Nat.eq_of_beq_eq_true hmask)

/-- **One test for all lists.** If the factors of the table pass the test that they are not zero,
then the factors of each list from the table pass it. -/
theorem checkFactors_of_table {A F : ℕ → Factor} {n c : ℕ} (hA : checkFactors A n = true)
    (hc : numbersBelow n c = true) (hF : IsListOf A c F) : checkFactors F 64 = true := by
  let test (f : Factor) := Bool.not (Nat.beq (ShortPoly.pointValue f.p) (ShortPoly.pointValue f.n))
  refine (all_true_iff (fun i => test (F i)) 64).2 fun i hi => ?_
  have hbelow : listNumber c i < n :=
    Nat.blt_eq ▸ (all_true_iff (fun j => Nat.blt (listNumber c j) n) 64).1 hc i hi
  rw [hF i hi]
  exact (all_true_iff (fun j => test (A j)) n).1 hA _ hbelow

/-- A stored value over the list `F` is a stored value over the list `F'`. -/
theorem HasValue.of_list {l : Filter ℝ} {F F' : ℕ → Factor} {mask κ : ℕ} {V : StoredValue}
    (hm : mask < 2 ^ 320) (h : ∀ i < 64, factorPower mask i = 31 ∨ F i = F' i)
    (hV : avoidsPlaces mask V = true) (hv : HasValue l F κ V) : HasValue l F' κ V := by
  unfold HasValue at hv ⊢
  refine hv.mono fun d z hd => hd.trans ?_
  exact val_eq_of_table h (fun a ha i _ hi =>
    factorPower_eq_zero_of_land (and_eq_zero_of_avoidsPlaces hm hV a ha) hi) _ _ _

/-- If the tree passes the test, the stored value of every leaf passes it. -/
private theorem avoidsPlaces_of_mem_entries {mask : ℕ} {T : ValueTree}
    (hT : T.avoidsPlaces mask = true) {x : ℕ × StoredValue} (hx : x ∈ T.entries []) :
    avoidsPlaces mask x.2 = true := by
  induction T with
  | leaf v =>
    change x ∈ [v] at hx
    cases List.mem_singleton.1 hx
    exact hT
  | node l r hl hr =>
    change lazyAnd (l.avoidsPlaces mask) (r.avoidsPlaces mask) = true at hT
    rw [lazyAnd_eq, Bool.and_eq_true] at hT
    exact (ValueTree.mem_entries_node.1 hx).elim (hl hT.1) (hr hT.2)

variable {t : ℕ → Template} {m : ℕ → MomentumChange} {q : ℕ → ZeroSector}

/-- **From the list of one sector to the list of another.** The tree `T` of labels has its stored
values over the list `F`; their powers avoid the places of the mask, and outside of these places the
two lists agree. No factor of the list `F` is zero. Then the labels have the same stored values over
the list `F'`. -/
theorem HaveValues.of_list {F F' : ℕ → Factor} {mask : ℕ} {T : ValueTree}
    (hm : mask < 2 ^ 320) (hF : checkFactors F 64 = true)
    (h : ∀ i < 64, factorPower mask i = 31 ∨ F i = F' i)
    (hT : T.avoidsPlaces mask = true) (hv : HaveValues F t m q (T.entries [])) :
    HaveValues F' t m q (T.entries []) := by
  intro l hl x hx
  have hsource : PathAssumptions l F t m q :=
    ⟨hl.le, hl.ne, hl.irr, factors_ne_zero hl.le hl.ne hF, hl.sources⟩
  exact (hv l hsource x hx).of_list hm h (avoidsPlaces_of_mem_entries hT hx)

/-- Some leaves of a tree of labels with stored values, as a new tree. The list `I` has the way to
each of them. -/
theorem HaveValues.select {F : ℕ → Factor} {T T' : ValueTree}
    (hv : HaveValues F t m q (T.entries [])) (I : List ℕ) (hI : T'.entries [] = I.map T.get) :
    HaveValues F t m q (T'.entries []) := by
  intro l hl x hx
  rw [hI] at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact hv l hl _ (T.get_mem i)

end QED.FourLoop.GroupV.Path

end
