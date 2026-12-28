/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceModelNear

/-!
# The sum over an open index

The step `close` of the trace program is the product with the matrix of an open index, summed over
the values of this index, modulo matrices that do not contribute to the trace if at most `g`
vectors follow (`near_close`). The index is closed afterwards (`leg_close`).

In a legal code an open index is a factor of the blade, or it is the index of a component of a
generator, or it is equal to the other open index. The three theorems `close_bit`, `close_dig`,
`close_delta` give the step in the three cases. `trace_val` is the trace of a state in which no
index is open.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.FourLoop.TraceModel (State Vect grade above lift op vect gam close direct delta tag)

variable {R : Type*} [CommRing R]

/-! ### Reading the tags -/

theorem code_digit {t b : ℕ} (hb : b < 128) (q : ℕ) :
    (128 * t + b) / 2 ^ (7 + 3 * q) % 8 = dig q t := by
  rw [dig, pow_add, ← Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 7 = 128 from rfl,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero, pow_mul]
  rfl

theorem tag_code {t b : ℕ} (hb : b < 128) (q i : ℕ) :
    tag (7 + 3 * q) i (.single (128 * t + b) (1 : R)) =
      if dig q t = i then .single (128 * (t - i * 8 ^ q) + b) 1 else 0 := by
  rw [tag, lift_single, one_smul, code_digit hb]
  split_ifs with h
  · have h1 : i * 8 ^ q ≤ t := by
      rw [← h, dig]
      exact (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)
    rw [pow_tag]
    congr 1
    omega
  · rfl

theorem delta_code {t b : ℕ} (hb : b < 128) : delta (.single (128 * t + b) (1 : R)) =
    if t.testBit 6 then .single (128 * (t - 64) + b) 1 else 0 := by
  rw [delta, lift_single, one_smul, show (128 * t + b).testBit 13 = t.testBit 6 from
    testBit_code_tag hb (i := 6)]
  split_ifs with h
  · have h1 : 64 ≤ t := Nat.ge_two_pow_of_testBit h
    rw [show 128 * t + b - 8192 = 128 * (t - 64) + b by omega]
  · rfl

theorem direct_code {t b : ℕ} (hb : b < 128) {q : ℕ} (hq : q < 2) (h : b.testBit (5 + q) = true)
    (dim : R) (g : ℕ) : direct dim g q (.single (128 * t + b) (1 : R)) =
    if t.testBit 6 then 0 else if grade b - 1 ≤ g then
      .single (128 * t + (b - 2 ^ (5 + q)))
        ((-1) ^ (1 + above b (5 + q)) * (dim - (grade b - 1 : ℕ))) else 0 := by
  rw [direct, lift_single, one_smul, show (128 * t + b).testBit 13 = t.testBit 6 from
    testBit_code_tag hb (i := 6), grade_code hb, above_code hb]
  have h1 := code_sub (bit_sub (5 + q) (by omega) b hb h) t 0
  rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at h1
  rw [h1]

theorem direct_delta {t b : ℕ} (hb : b < 128) (q : ℕ) (h : t.testBit 6 = true) (dim : R) (g : ℕ) :
    direct dim g q (.single (128 * t + b) (1 : R)) = 0 := by
  rw [direct, lift_single, one_smul, show (128 * t + b).testBit 13 = t.testBit 6 from
    testBit_code_tag hb (i := 6), h, ite_eq_left rfl]

theorem tag_other {t b : ℕ} (hb : b < 128) {q i : ℕ} (h : dig q t ≠ i) :
    tag (7 + 3 * q) i (.single (128 * t + b) (1 : R)) = 0 := by
  rw [tag_code hb, ite_eq_right h]

/-- The step for a code whose digit is zero. -/
theorem close_zero {t b : ℕ} (hb : b < 128) {q : ℕ} (h : dig q t = 0) (dim : R)
    (B : ℕ → Vect R) (g : ℕ) : close dim B g q (.single (128 * t + b) (1 : R)) =
      gam g (1 - q) (delta (.single (128 * t + b) (1 : R))) +
        direct dim g q (.single (128 * t + b) (1 : R)) := by
  have h1 : tag (7 + 3 * q) 0 (.single (128 * t + b) (1 : R)) = .single (128 * t + b) 1 := by
    rw [tag_code hb, ite_eq_left h, zero_mul, Nat.sub_zero]
  rw [close, LinearMap.add_apply, LinearMap.sum_apply, sum_eq_zero, zero_add, LinearMap.comp_apply,
    h1, LinearMap.add_apply, LinearMap.comp_apply]
  intro i _
  rw [LinearMap.comp_apply, tag_other hb (by omega), map_zero]

/-- The step for a code whose digit is that of the generator `i`. -/
theorem close_digit {t b : ℕ} (hb : b < 128) {q i : ℕ} (hi : i < 5)
    (h : dig q t = i + 1) (dim : R) (B : ℕ → Vect R) (g : ℕ) :
    close dim B g q (.single (128 * t + b) (1 : R)) =
      vect g 0 (B i) (.single (128 * (t - (i + 1) * 8 ^ q) + b) 1) := by
  rw [close, LinearMap.add_apply, LinearMap.sum_apply, sum_eq_single i, LinearMap.comp_apply,
    LinearMap.comp_apply, tag_other hb (i := 0) (by omega), map_zero, add_zero,
    tag_code hb, ite_eq_left h]
  · intro j _ hj
    rw [LinearMap.comp_apply, tag_other hb (by omega), map_zero]
  · exact fun h1 => absurd (mem_range.mpr hi) h1

/-! ### What remains is legal -/

section Cases

variable {o : ℕ → Bool} {t b q : ℕ}

theorem delta_sub : ∀ t < 128, t.testBit 6 = true → (t - 64).testBit 6 = false ∧
    dig 0 (t - 64) = dig 0 t ∧ dig 1 (t - 64) = dig 1 t := by decide +kernel

theorem dig_sub₂ : ∀ q < 2, ∀ t < 128, ∀ i < 5, dig q t = i + 1 →
    dig (1 - q) (t - (i + 1) * 8 ^ q) = dig (1 - q) t := by decide +kernel

theorem dig_sub₃ : ∀ q < 2, ∀ t < 128, ∀ i < 5, dig q t = i + 1 →
    (t - (i + 1) * 8 ^ q).testBit 6 = t.testBit 6 := by decide +kernel

/-- The three places of an open index. -/
theorem legal_open (hq : q < 2) (ho : o q = true) (hl : Legal o t b = true) :
    (b.testBit (5 + q) = true ∧ dig q t = 0 ∧ t.testBit 6 = false) ∨
      (b.testBit (5 + q) = false ∧ t.testBit 6 = true ∧ dig q t = 0) ∨
        (b.testBit (5 + q) = false ∧ t.testBit 6 = false ∧ ∃ i < 5, dig q t = i + 1) := by
  have h := ((legal_iff o hq t b).mp hl).1
  rw [ho] at h
  rcases h1 : b.testBit (5 + q) with _ | _
  · rw [h1] at h
    rcases slot_open h with h2 | h2
    · exact .inr (.inl ⟨rfl, h2⟩)
    · exact .inr (.inr ⟨rfl, h2⟩)
  · rw [h1] at h
    obtain ⟨-, h2, h3⟩ := slot_bit h
    exact .inl ⟨rfl, h2, h3⟩

theorem legal_bit (hq : q < 2) (hb : b < 128) (hl : Legal o t b = true)
    (h : b.testBit (5 + q) = true) (h1 : dig q t = 0) (h2 : t.testBit 6 = false) :
    Legal (Function.update o q false) t (b - 2 ^ (5 + q)) = true := by
  have h3 := ((legal_iff o hq t b).mp hl).2
  rw [legal_iff _ hq, Function.update_self, Function.update_of_ne (by omega), h1,
    (bits_same (5 + q) (by omega) b hb).2 h,
    (bits_other (5 + q) (by omega) b hb (5 + (1 - q)) (by omega)).2 ⟨by omega, h⟩]
  exact ⟨by rw [h2]; rfl, h3⟩

theorem legal_dig (hq : q < 2) (ht : t < 128) (hl : Legal o t b = true) {i : ℕ} (hi : i < 5)
    (h : b.testBit (5 + q) = false) (h1 : dig q t = i + 1) (h2 : t.testBit 6 = false) :
    Legal (Function.update o q false) (t - (i + 1) * 8 ^ q) b = true := by
  have h3 := ((legal_iff o hq t b).mp hl).2
  rw [legal_iff _ hq, Function.update_self, Function.update_of_ne (by omega),
    (dig_sub q hq t ht i hi h1).2, dig_sub₂ q hq t ht i hi h1, dig_sub₃ q hq t ht i hi h1, h]
  exact ⟨by rw [h2]; rfl, h3⟩

theorem slot_delta {o bit : Bool} {d : ℕ} (h : slot o bit d true = true) :
    o = true ∧ bit = false ∧ d = 0 := by
  cases o <;> cases bit <;> simp_all [slot]

/-- If the two open indices are equal, then without the factor `δ` no index is open. -/
theorem legal_delta (hq : q < 2) (ht : t < 128) (hl : Legal o t b = true)
    (h : t.testBit 6 = true) : o (1 - q) = true ∧ dig q t = 0 ∧
      Legal (Function.update (Function.update o q false) (1 - q) false) (t - 64) b = true := by
  obtain ⟨h1, h2⟩ := (legal_iff o hq t b).mp hl
  rw [h] at h1 h2
  obtain ⟨-, h3, h4⟩ := slot_delta h1
  obtain ⟨h5, h6, h7⟩ := slot_delta h2
  obtain ⟨h8, h9, h10⟩ := delta_sub t ht h
  have h11 : dig q (t - 64) = dig q t ∧ dig (1 - q) (t - 64) = dig (1 - q) t := by
    interval_cases q
    · exact ⟨h9, h10⟩
    · exact ⟨h10, h9⟩
  refine ⟨h5, h4, ?_⟩
  rw [legal_iff _ hq, Function.update_self, Function.update_of_ne (by omega),
    Function.update_self, h3, h6, h8, h11.1, h11.2, h4, h7]
  exact ⟨rfl, rfl⟩

theorem update_delta (hq : q < 2) (h : o (1 - q) = true) :
    Function.update (Function.update (Function.update o q false) (1 - q) false) (1 - q) true =
      Function.update o q false := by
  rw [Function.update_idem]
  refine Function.update_eq_self_iff.mpr ?_
  rw [Function.update_of_ne (by omega), h]

/-- **The closed index does not occur any more.** -/
theorem leg_close {S : State R} (dim : R) (B : ℕ → Vect R) (g : ℕ) (hq : q < 2) (ho : o q = true)
    (hS : S ∈ Leg R o) : close dim B g q S ∈ Leg R (Function.update o q false) := by
  refine leg_map _ _ (fun t ht b hb hl => ?_) hS
  rcases legal_open hq ho hl with ⟨h, h1, h2⟩ | ⟨h, h2, h1⟩ | ⟨h, h2, i, hi, h1⟩
  · rw [close_zero hb h1, delta_code hb, h2, ite_eq_right (by simp), map_zero, zero_add,
      direct_code hb hq h, h2, ite_eq_right (by simp)]
    split_ifs
    · exact single_mem_leg ht (sub_lt_code hb _) (legal_bit hq hb hl h h1 h2) _
    · exact Submodule.zero_mem _
  · obtain ⟨h3, -, h4⟩ := legal_delta hq ht hl h2
    rw [close_zero hb h1, delta_code hb, h2, ite_eq_left rfl, direct_delta hb q h2, add_zero,
      ← update_delta hq h3]
    exact leg_gam g (by omega) (Function.update_self ..)
      (single_mem_leg ((Nat.sub_le _ _).trans_lt ht) hb h4 1)
  · rw [close_digit hb hi h1]
    exact leg_vect _ _ _ (single_mem_leg ((Nat.sub_le _ _).trans_lt ht) hb
      (legal_dig hq ht hl hi h h1 h2) 1)

end Cases

/-! ### The values -/

section Values

theorem no_tags : ∀ t < 128, dig 0 t = 0 → dig 1 t = 0 → t.testBit 6 = false → t = 0 := by
  decide +kernel

theorem grade_pos : ∀ b < 128, b ≠ 0 → grade b ≠ 0 := by decide +kernel

variable {D : ℕ} {A : Type*} [Ring A] [Algebra R A] {G : Gammas R A D} [Invertible (2 : R)]
  {τ : A →ₗ[R] R} {V : ℕ → Fin D → R} (β : ℕ → Fin D)

omit [Invertible (2 : R)] in
theorem vecs_update {q j : ℕ} (hj : j ≠ 5 + q) (a : Fin D) :
    vecs V (Function.update β q a) j = vecs V β j := by
  rw [vecs, vecs]
  split_ifs with h
  · rfl
  · rw [Function.update_of_ne (by omega)]

omit [Invertible (2 : R)] in
theorem vecs_self (q : ℕ) (a : Fin D) :
    vecs V (Function.update β q a) (5 + q) = Pi.single a 1 := by
  rw [vecs, ite_eq_right (by omega), Nat.add_sub_cancel_left, Function.update_self]

omit [Invertible (2 : R)] in
/-- A blade without the matrix of the index does not depend on the index. -/
theorem blade_update {q b : ℕ} (h : b.testBit (5 + q) = false) (a : Fin D) :
    blade (vecs V (Function.update β q a)) b = blade (vecs V β) b := by
  rw [blade, blade]
  refine congrArg wedge (List.map_congr_left fun j hj => vecs_update β ?_ a)
  rintro rfl
  rw [bits, List.mem_filter] at hj
  rw [h] at hj
  exact absurd hj.2 (by simp)

omit [Invertible (2 : R)] in
theorem tagVal_update {q t : ℕ} (hq : q < 2) (h : dig q t = 0) (h1 : t.testBit 6 = false)
    (a : Fin D) : tagVal V (Function.update β q a) t = tagVal V β t := by
  rw [tagVal_eq V _ hq, tagVal_eq V _ hq, h, h1, digit, digit, digit, digit,
    Function.update_of_ne (show 1 - q ≠ q by omega)]
  simp only [Bool.false_eq_true, ite_false, ite_true]

variable [IsDomain R] [CharZero R] (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x))
  {o : ℕ → Bool}

include hD hτ

/-- The index is a factor of the blade. -/
theorem close_bit {t b q : ℕ} (hq : q < 2) (hb : b < 128) (h : b.testBit (5 + q) = true)
    (h1 : dig q t = 0) (h2 : t.testBit 6 = false) (B : ℕ → Vect R) (g : ℕ) :
    val G V β (close (D : R) B g q (.single (128 * t + b) 1)) ≡
      ∑ a, val G V (Function.update β q a) (.single (128 * t + b) 1) * G.g a
        [SMOD Null G τ g] := by
  have h3 : ∑ a, val G V (Function.update β q a) (.single (128 * t + b) 1) * G.g a =
      tagVal V β t • (((-1) ^ (1 + above b (5 + q)) * ((D : R) - (grade b - 1 : ℕ))) •
        G.blade (blade (vecs V β) (b - 2 ^ (5 + q)))) := by
    rw [← sum_index G (by omega) hb h (fun a => vecs V (Function.update β q a)) (vecs V β)
      (vecs_self β q) fun a j hj => vecs_update β hj a, smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [val_single G V _ hb, one_mul, tagVal_update β hq h1 h2, smul_mul_assoc]
  rw [h3, close_zero hb h1, delta_code hb, h2, ite_eq_right (by simp), map_zero, zero_add,
    direct_code hb hq h, h2, ite_eq_right (by simp)]
  have hb' := sub_lt_code hb (2 ^ (5 + q))
  split_ifs with h4
  · rw [val_single G V β hb', smul_smul, mul_comm]
  · rw [map_zero]
    have h5 := grade_sub (5 + q) (by omega) b hb h
    exact (SModEq.zero.mpr (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (null_blade hD hτ _ hb' (by omega))))).symm

/-- The index is that of a component of the generator `i`. -/
theorem close_dig {t b q i : ℕ} (hq : q < 2) (ht : t < 128) (hb : b < 128) (hi : i < 5)
    (h : b.testBit (5 + q) = false) (h1 : dig q t = i + 1) (h2 : t.testBit 6 = false)
    (hl : Legal o t b = true) {B : ℕ → Vect R} (hB : IsVect V (B i) (V i)) (g : ℕ) :
    val G V β (close (D : R) B g q (.single (128 * t + b) 1)) ≡
      ∑ a, val G V (Function.update β q a) (.single (128 * t + b) 1) * G.g a
        [SMOD Null G τ g] := by
  have ht' : t - (i + 1) * 8 ^ q < 128 := (Nat.sub_le _ _).trans_lt ht
  have h3 := near_vect (G := G) β hD hτ g 0 hB
    (single_mem_leg ht' hb (legal_dig hq ht hl hi h h1 h2) (1 : R))
  rw [close_digit hb hi h1]
  refine h3.trans ?_
  convert SModEq.rfl using 1
  obtain ⟨h4, h5⟩ := dig_sub q hq t ht i hi h1
  have h6 (a) : tagVal V (Function.update β q a) t =
      V i a * tagVal V β (t - (i + 1) * 8 ^ q) := by
    have h7 := tagVal_dig V (Function.update β q a) hq ht' h5 hi
    rwa [Nat.sub_add_cancel h4, Function.update_self, tagVal_update β hq h5
      (by rw [dig_sub₃ q hq t ht i hi h1, h2])] at h7
  rw [pow_zero, one_smul, val_single G V β hb, one_mul,
    show G.slash (V i) = ∑ a, V i a • G.g a from rfl, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [val_single G V _ hb, h6, one_mul, blade_update β h]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The two open indices are equal. -/
theorem close_delta {t b q : ℕ} (hq : q < 2) (ht : t < 128) (hb : b < 128)
    (h : b.testBit (5 + q) = false) (h2 : t.testBit 6 = true)
    (hl : Legal o t b = true) (B : ℕ → Vect R) (g : ℕ) :
    val G V β (close (D : R) B g q (.single (128 * t + b) 1)) ≡
      ∑ a, val G V (Function.update β q a) (.single (128 * t + b) 1) * G.g a
        [SMOD Null G τ g] := by
  obtain ⟨h3, h1, h4⟩ := legal_delta hq ht hl h2
  have ht' : t - 64 < 128 := (Nat.sub_le _ _).trans_lt ht
  have h5 := near_gam (G := G) (V := V) β hD hτ g (q := 1 - q) (by omega)
    (Function.update_self ..) (single_mem_leg ht' hb h4 (1 : R))
  rw [close_zero hb h1, delta_code hb, h2, ite_eq_left rfl, direct_delta hb q h2, add_zero]
  refine h5.trans ?_
  convert SModEq.rfl using 1
  obtain ⟨h6, h7, h8⟩ := delta_sub t ht h2
  have h9 : dig q (t - 64) = 0 := by
    rw [← h1]
    interval_cases q
    · exact h7
    · exact h8
  have h10 (a) : tagVal V (Function.update β q a) t =
      (if a = β (1 - q) then 1 else 0) * tagVal V β (t - 64) := by
    have h11 := tagVal_delta V (Function.update β q a) hq ht' h6
    rwa [Nat.sub_add_cancel (Nat.ge_two_pow_of_testBit h2 : 64 ≤ t), Function.update_self,
      Function.update_of_ne (by omega), tagVal_update β hq h9 h6] at h11
  rw [val_single G V β hb, one_mul, sum_eq_single (β (1 - q))]
  · rw [val_single G V _ hb, h10, ite_eq_left rfl, one_mul, one_mul, blade_update β h]
  · intro a _ ha
    rw [val_single G V _ hb, h10, ite_eq_right ha, zero_mul, mul_zero, zero_smul, zero_mul]
  · exact fun h11 => absurd (mem_univ _) h11

/-- **The step `close` is the product with the matrix of an open index, summed over the index.** -/
theorem near_close {S : State R} {q : ℕ} (hq : q < 2) (ho : o q = true) {B : ℕ → Vect R}
    (hB : ∀ i < 5, IsVect V (B i) (V i)) (g : ℕ) (hS : S ∈ Leg R o) :
    val G V β (close (D : R) B g q S) ≡ ∑ a, val G V (Function.update β q a) S * G.g a
      [SMOD Null G τ g] := by
  have h := leg_map (Null G τ g) (val G V β ∘ₗ close (D : R) B g q -
    ∑ a, LinearMap.mulRight R (G.g a) ∘ₗ val G V (Function.update β q a))
    (fun t ht b hb hl => ?_) hS
  · rw [SModEq.sub_mem]
    rwa [LinearMap.sub_apply, LinearMap.sum_apply] at h
  · rw [LinearMap.sub_apply, LinearMap.sum_apply]
    refine SModEq.sub_mem.mp ?_
    rcases legal_open hq ho hl with ⟨h, h1, h2⟩ | ⟨h, h2, h1⟩ | ⟨h, h2, i, hi, h1⟩
    · exact close_bit β hD hτ hq hb h h1 h2 B g
    · exact close_delta β hD hτ hq ht hb h h2 hl B g
    · exact close_dig β hD hτ hq ht hb hi h h1 h2 hl (hB i hi) g

/-- **The trace of a state without open indices** is `4` times the coefficient of the unit. -/
theorem trace_val (h1 : τ 1 = 4) {S : State R} (h0 : o 0 = false) (h0' : o 1 = false)
    (hS : S ∈ Leg R o) : τ (val G V β S) = 4 * S 0 := by
  have h := leg_map (⊥ : Submodule R R) (τ ∘ₗ val G V β - (4 : R) • Finsupp.lapply 0)
    (fun t ht b hb hl => ?_) hS
  · rwa [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h
  · rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
    change τ (val G V β (.single (128 * t + b) 1)) = 4 * (Finsupp.single (128 * t + b) (1 : R)) 0
    rw [Legal, Bool.and_eq_true, h0, h0'] at hl
    obtain ⟨-, h2, h3⟩ := slot_closed hl.1
    obtain ⟨-, h4, -⟩ := slot_closed hl.2
    have ht0 : t = 0 := no_tags t ht h2 h4 h3
    subst ht0
    rw [val_single G V β hb, one_mul, map_smul, smul_eq_mul, Nat.mul_zero, Nat.zero_add]
    rcases Nat.eq_zero_or_pos (grade b) with h5 | h5
    · have hb0 : b = 0 := by
        have h6 := length_bits b hb
        rw [h5] at h6
        by_contra hb0
        exact absurd h5 (grade_pos b hb hb0)
      subst hb0
      have h7 : blade (vecs V β) 0 = 1 := by
        rw [blade, List.eq_nil_of_length_eq_zero ((length_bits 0 hb).trans h5)]
        rfl
      rw [h7, G.blade_one, h1, Finsupp.single_eq_same, mul_comm]
      simp [tagVal, digit, dig]
    · have hb0 : b ≠ 0 := by
        rintro rfl
        exact absurd h5 (by decide)
      rw [trace_null (null_blade (G := G) hD hτ _ hb h5), mul_zero,
        Finsupp.single_eq_of_ne (Ne.symm hb0), mul_zero]

end Values

end QED.FourLoop.TraceBlade.Code

end
