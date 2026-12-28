/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceModelCut

/-!
# The matrices of codes, and the steps of the trace program

A code is a number `128 * t + b`: the blade `b` and the tags `t`. At given values `β 0`, `β 1` of
the two open indices a state is a matrix, `val`.

* `Legal`: the codes in which each open index occurs exactly once;
* `near_vect`: the product with a slashed vector;
* `near_gam`: the product with the matrix of an index, which is opened;
* `near_close`: the product with the matrix of an open index, summed over the index;
* `val_around`: the sum over an index around a state;
* `near_cut`: the blades of high grade.

All these statements are modulo matrices that do not contribute to the trace if at most `g` vectors
follow.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.FourLoop.TraceModel (State Vect grade above lift op dot tagged vect gam close direct delta
  around)

/-! ### Codes -/

theorem testBit_code {t b i : ℕ} (hb : b < 128) (hi : i < 7) :
    (128 * t + b).testBit i = b.testBit i := by
  have h := Nat.testBit_two_pow_mul_add t (i := 7) hb i
  rwa [ite_eq_left hi] at h

theorem testBit_code_tag {t b i : ℕ} (hb : b < 128) :
    (128 * t + b).testBit (7 + i) = t.testBit i := by
  have h := Nat.testBit_two_pow_mul_add t (i := 7) hb (7 + i)
  rwa [ite_eq_right (by omega), Nat.add_sub_cancel_left] at h

theorem grade_code {t b : ℕ} (hb : b < 128) : grade (128 * t + b) = grade b := by
  rw [grade, grade]
  congr 1
  exact filter_congr fun i hi => by rw [testBit_code hb (mem_range.mp hi)]

theorem above_code {t b : ℕ} (hb : b < 128) (i : ℕ) : above (128 * t + b) i = above b i := by
  rw [above, above]
  congr 1
  exact filter_congr fun j hj => by rw [testBit_code hb (mem_range.mp hj)]

theorem grade_add : ∀ i < 7, ∀ b < 128, b.testBit i = false → grade (b + 2 ^ i) = grade b + 1 := by
  decide +kernel

theorem grade_sub : ∀ i < 7, ∀ b < 128, b.testBit i = true → grade (b - 2 ^ i) + 1 = grade b := by
  decide +kernel

theorem bit_add : ∀ i < 7, ∀ b < 128, b.testBit i = false → b + 2 ^ i < 128 := by decide +kernel

theorem bit_sub : ∀ i < 7, ∀ b < 128, b.testBit i = true → 2 ^ i ≤ b := by decide +kernel

/-- The digit of the index `q` in the tags. -/
def dig (q t : ℕ) : ℕ := t / 8 ^ q % 8

/-- One index in the code `128 * t + b`: if it is open, then it is a factor of the blade, or it has
a tag, or it is in the factor `δ`; exactly one of these. If it is not open, it does not occur. -/
def slot (o bit : Bool) (d : ℕ) (δ : Bool) : Bool :=
  if o then d ≤ 5 && (if bit then d == 0 && !δ else if δ then d == 0 else d != 0)
  else !bit && d == 0 && !δ

/-- The codes in which the index `q` occurs exactly once if `o q`, and not at all otherwise. -/
def Legal (o : ℕ → Bool) (t b : ℕ) : Bool :=
  slot (o 0) (b.testBit 5) (dig 0 t) (t.testBit 6) &&
    slot (o 1) (b.testBit 6) (dig 1 t) (t.testBit 6)

/-- The states whose codes are legal. -/
noncomputable def Leg (R : Type*) [CommRing R] (o : ℕ → Bool) : Submodule R (State R) :=
  Submodule.span R {S | ∃ t < 128, ∃ b < 128, Legal o t b = true ∧
    S = Finsupp.single (128 * t + b) 1}

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] (G : Gammas R A D)
  [Invertible (2 : R)] (τ : A →ₗ[R] R) (V : ℕ → Fin D → R) (β : ℕ → Fin D)

/-- The vectors of the seven factors: the five generators and the unit vectors of the indices. -/
def vecs (j : ℕ) : Fin D → R := if j < 5 then V j else Pi.single (β (j - 5)) 1

/-- The factor of a digit of the tags: the component of a generator. -/
def digit (q d : ℕ) : R := if d = 0 then 1 else V (d - 1) (β q)

/-- The product of the tags. -/
def tagVal (t : ℕ) : R := digit V β 0 (dig 0 t) * digit V β 1 (dig 1 t) *
  if t.testBit 6 then (if β 0 = β 1 then 1 else 0) else 1

/-- **The matrix of a state.** -/
noncomputable def val : State R →ₗ[R] A := Finsupp.linearCombination R fun c =>
  tagVal V β (c / 128) • G.blade (blade (vecs V β) (c % 128))

theorem val_single {t b : ℕ} (hb : b < 128) (r : R) :
    val G V β (.single (128 * t + b) r) = (r * tagVal V β t) • G.blade (blade (vecs V β) b) := by
  rw [val, Finsupp.linearCombination_single, smul_smul, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hb, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

omit [Invertible (2 : R)] in
theorem lift_single (f : ℕ → State R) (c : ℕ) (r : R) : lift f (.single c r) = r • f c := by
  rw [lift, Finsupp.linearCombination_single]

variable {G τ} [IsDomain R] [CharZero R]

theorem null_blade (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x)) (u : ℕ → Fin D → R) {g b : ℕ}
    (hb : b < 128) (hg : g < grade b) : G.blade (blade u b) ∈ Null G τ g :=
  null_wedge hD hτ (by rwa [List.length_map, length_bits b hb])

/-- The operation that adds the factor `i`. -/
theorem near_add (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x)) {g n i t b : ℕ} (hi : i < 7)
    (hb : b < 128) (r : R) : val G V β (TraceModel.wedge g n i (.single (128 * t + b) r)) -
      ((-1) ^ n * (r * tagVal V β t)) •
        G.blade (blade (vecs V β) b * vec (vecs V β i)) ∈ Null G τ g := by
  rw [blade_mul_vec _ hi hb]
  have h1 := testBit_code (t := t) hb hi
  rcases hs : b.testBit i with _ | _
  · have hb' := bit_add i hi b hb hs
    have hn := null_blade (G := G) (τ := τ) hD hτ (vecs V β) (g := g) hb'
    rw [grade_add i hi b hb hs] at hn
    rw [TraceModel.wedge]
    split_ifs with h0 h2
    · exact absurd h2 (by simp)
    · rw [LinearMap.zero_apply, map_zero, zero_sub]
      exact neg_mem (Submodule.smul_mem _ _ (by
        rw [map_smul]; exact Submodule.smul_mem _ _ (hn (by omega))))
    · rename_i h2
      exact absurd h2 (by simp)
    · rw [op, lift_single, h1, hs, grade_code hb, above_code hb]
      split_ifs with h3
      · rw [Finsupp.smul_single, Nat.sub_zero, add_assoc, val_single G V β hb', map_smul,
          smul_smul]
        convert Submodule.zero_mem _
        rw [sub_eq_zero]
        congr 1
        simp only [smul_eq_mul]
        ring
      · rw [smul_zero, map_zero, zero_sub, map_smul]
        exact neg_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hn (by
          simp only [true_and] at h3; omega))))
  · convert Submodule.zero_mem _
    rw [ite_eq_left rfl, map_zero, smul_zero, sub_zero, TraceModel.wedge]
    split_ifs
    · rw [LinearMap.zero_apply, map_zero]
    · rw [op, lift_single, h1, hs]
      simp

/-- The operations that remove the factor `j` and add the tags `s`. -/
theorem near_sub (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x)) {g n j s t b : ℕ} (hj : j < 7)
    (hb : b < 128) (d r : R) :
    val G V β (op j true (g + 1) n (128 * s) (2 ^ j) d (.single (128 * t + b) r)) -
      (if b.testBit j then ((-1) ^ (n + above b j) * d * r * tagVal V β (t + s)) •
        G.blade (blade (vecs V β) (b - 2 ^ j)) else 0) ∈ Null G τ g := by
  rw [op, lift_single, testBit_code hb hj, grade_code hb, above_code hb]
  rcases hs : b.testBit j with _ | _
  · simp
  · have hb' := bit_sub j hj b hb hs
    have hb2 : b - 2 ^ j < 128 := (Nat.sub_le _ _).trans_lt hb
    have hn := null_blade (G := G) (τ := τ) hD hτ (vecs V β) (g := g) hb2
    have h1 := grade_sub j hj b hb hs
    rw [ite_eq_left rfl]
    split_ifs with h3
    · rw [Finsupp.smul_single, show 128 * t + b + 128 * s - 2 ^ j = 128 * (t + s) + (b - 2 ^ j) by
        omega, val_single G V β hb2]
      convert Submodule.zero_mem _
      rw [sub_eq_zero]
      congr 1
      simp only [smul_eq_mul]
      ring
    · rw [smul_zero, map_zero, zero_sub]
      exact neg_mem (Submodule.smul_mem _ _ (hn (by simp only [true_and] at h3; omega)))

/-! ### Tags -/

theorem dig_add₁ : ∀ q < 2, ∀ t < 128, ∀ i < 5, dig q t = 0 →
    t + (i + 1) * 8 ^ q < 128 ∧ dig q (t + (i + 1) * 8 ^ q) = i + 1 := by decide +kernel

theorem dig_add₂ : ∀ q < 2, ∀ t < 128, ∀ i < 5, dig q t = 0 →
    dig (1 - q) (t + (i + 1) * 8 ^ q) = dig (1 - q) t := by decide +kernel

theorem dig_add₃ : ∀ q < 2, ∀ t < 128, ∀ i < 5, dig q t = 0 →
    (t + (i + 1) * 8 ^ q).testBit 6 = t.testBit 6 := by decide +kernel

theorem dig_add (q : ℕ) (hq : q < 2) (t : ℕ) (ht : t < 128) (i : ℕ) (hi : i < 5)
    (h : dig q t = 0) : t + (i + 1) * 8 ^ q < 128 ∧
    dig q (t + (i + 1) * 8 ^ q) = i + 1 ∧ dig (1 - q) (t + (i + 1) * 8 ^ q) = dig (1 - q) t ∧
      (t + (i + 1) * 8 ^ q).testBit 6 = t.testBit 6 :=
  have h1 := dig_add₁ q hq t ht i hi h
  ⟨h1.1, h1.2, dig_add₂ q hq t ht i hi h, dig_add₃ q hq t ht i hi h⟩

theorem dig_sub : ∀ q < 2, ∀ t < 128, ∀ i < 5, dig q t = i + 1 → (i + 1) * 8 ^ q ≤ t ∧
    dig q (t - (i + 1) * 8 ^ q) = 0 := by decide +kernel

theorem delta_add : ∀ t < 128, t.testBit 6 = false → t + 64 < 128 ∧ (t + 64).testBit 6 = true ∧
    dig 0 (t + 64) = dig 0 t ∧ dig 1 (t + 64) = dig 1 t := by decide +kernel

theorem delta_only : ∀ t < 128, t.testBit 6 = true → dig 0 t = 0 → dig 1 t = 0 → t = 64 := by
  decide +kernel

theorem bits_add : ∀ i < 7, ∀ b < 128, ∀ j < 7, j ≠ i → b.testBit i = false →
    (b + 2 ^ i).testBit j = b.testBit j := by decide +kernel

theorem bits_sub : ∀ i < 7, ∀ b < 128, ∀ j < 7, j ≠ i → b.testBit i = true →
    (b - 2 ^ i).testBit j = b.testBit j := by decide +kernel

theorem bits_other (i : ℕ) (hi : i < 7) (b : ℕ) (hb : b < 128) (j : ℕ) (hj : j < 7) :
    (j ≠ i ∧ b.testBit i = false → (b + 2 ^ i).testBit j = b.testBit j) ∧
      (j ≠ i ∧ b.testBit i = true → (b - 2 ^ i).testBit j = b.testBit j) :=
  ⟨fun h => bits_add i hi b hb j hj h.1 h.2, fun h => bits_sub i hi b hb j hj h.1 h.2⟩

theorem bits_same : ∀ i < 7, ∀ b < 128, (b.testBit i = false → (b + 2 ^ i).testBit i = true) ∧
    (b.testBit i = true → (b - 2 ^ i).testBit i = false) := by decide +kernel

theorem legal_iff (o : ℕ → Bool) {q : ℕ} (hq : q < 2) (t b : ℕ) : Legal o t b = true ↔
    slot (o q) (b.testBit (5 + q)) (dig q t) (t.testBit 6) = true ∧
      slot (o (1 - q)) (b.testBit (5 + (1 - q))) (dig (1 - q) t) (t.testBit 6) = true := by
  rw [Legal, Bool.and_eq_true]
  interval_cases q
  · rfl
  · exact and_comm

omit [CharZero R] [IsDomain R] [Invertible (2 : R)] in
theorem tagVal_eq {q : ℕ} (hq : q < 2) (t : ℕ) : tagVal V β t =
    digit V β q (dig q t) * digit V β (1 - q) (dig (1 - q) t) *
      if t.testBit 6 then (if β q = β (1 - q) then 1 else 0) else 1 := by
  rw [tagVal]
  interval_cases q
  · rfl
  · rw [mul_comm (digit V β 0 _)]
    simp only [Nat.sub_self, eq_comm]

omit [CharZero R] [IsDomain R] [Invertible (2 : R)] in
theorem tagVal_dig {q t i : ℕ} (hq : q < 2) (ht : t < 128) (h : dig q t = 0) (hi : i < 5) :
    tagVal V β (t + (i + 1) * 8 ^ q) = V i (β q) * tagVal V β t := by
  obtain ⟨-, h1, h2, h3⟩ := dig_add q hq t ht i hi h
  rw [tagVal_eq V β hq, tagVal_eq V β hq, h1, h2, h3, h]
  simp only [digit, Nat.add_one_ne_zero, ite_false, ite_true, Nat.add_sub_cancel]
  ring

omit [CharZero R] [IsDomain R] [Invertible (2 : R)] in
theorem tagVal_delta {q t : ℕ} (hq : q < 2) (ht : t < 128) (h : t.testBit 6 = false) :
    tagVal V β (t + 64) = (if β q = β (1 - q) then 1 else 0) * tagVal V β t := by
  obtain ⟨-, h1, h2, h3⟩ := delta_add t ht h
  have h4 : dig q (t + 64) = dig q t ∧ dig (1 - q) (t + 64) = dig (1 - q) t := by
    interval_cases q
    · exact ⟨h2, h3⟩
    · exact ⟨h3, h2⟩
  rw [tagVal_eq V β hq, tagVal_eq V β hq, h1, h4.1, h4.2, h]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

/-! ### Legal states -/

omit [CharZero R] [IsDomain R] [Invertible (2 : R)] in
theorem single_mem_leg {o : ℕ → Bool} {t b : ℕ} (ht : t < 128) (hb : b < 128)
    (h : Legal o t b = true) (r : R) : Finsupp.single (128 * t + b) r ∈ Leg R o := by
  have h1 := Submodule.smul_mem _ r (Submodule.subset_span (s := {S : State R | ∃ t < 128,
    ∃ b < 128, Legal o t b = true ∧ S = Finsupp.single (128 * t + b) 1}) ⟨t, ht, b, hb, h, rfl⟩)
  rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h1

omit [CharZero R] [IsDomain R] [Invertible (2 : R)] in
/-- A linear map that is right on the legal codes is right on the legal states. -/
theorem leg_map {o : ℕ → Bool} {M : Type*} [AddCommGroup M] [Module R M] (N : Submodule R M)
    (f : State R →ₗ[R] M) (h : ∀ t < 128, ∀ b < 128, Legal o t b = true →
      f (.single (128 * t + b) 1) ∈ N) {S : State R} (hS : S ∈ Leg R o) : f S ∈ N := by
  have h1 : Leg R o ≤ N.comap f := Submodule.span_le.mpr (by
    rintro _ ⟨t, ht, b, hb, hl, rfl⟩
    exact h t ht b hb hl)
  exact h1 hS

omit [CharZero R] [IsDomain R] [Invertible (2 : R)] in
theorem leg_op {o' : ℕ → Bool} {t b i g n x y : ℕ} {v : Bool} {d : R} (hb : b < 128) (hi : i < 7)
    (h : b.testBit i = v → ∃ t' < 128, ∃ b' < 128, 128 * t + b + x - y = 128 * t' + b' ∧
      Legal o' t' b' = true) :
    op i v g n x y d (.single (128 * t + b) 1) ∈ Leg R o' := by
  rw [op, lift_single, testBit_code hb hi]
  split_ifs with h1
  · obtain ⟨t', ht', b', hb', h2, h3⟩ := h h1.1
    rw [h2, Finsupp.smul_single]
    exact single_mem_leg ht' hb' h3 _
  · rw [smul_zero]
    exact Submodule.zero_mem _

end QED.FourLoop.TraceBlade.Code

end
