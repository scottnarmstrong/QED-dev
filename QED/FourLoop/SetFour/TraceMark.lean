/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceModelClose
public import QED.FourLoop.SetFour.TraceShareModel

/-!
# The product of a state with a component of a vector

* `val_mark`, `leg_mark`: the step `mark` is the product with `v_μ` for a new index `μ`, which is
  open afterwards;
* `val_subst`, `leg_subst`: the step `subst` is the product with `v_μ`, summed over the open index
  `μ`, which is closed afterwards.

Both statements are exact, for every number of directions.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.FourLoop.TraceModel (State Vect grade above lift op tag delta mark subst)

variable {R : Type*} [CommRing R] {o : ℕ → Bool} {S : State R}

theorem mark_code (t b n q : ℕ) (w : ℕ → ℤ) :
    mark n (7 + 3 * q) w (.single (128 * t + b) (1 : R)) =
      ∑ i ∈ range 5, ((-1) ^ n * (w i : R)) • .single (128 * (t + (i + 1) * 8 ^ q) + b) 1 := by
  rw [mark, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, lift_single, one_smul, pow_tag]
  congr 2
  ring

/-- **The new index is open.** -/
theorem leg_mark (n : ℕ) {q : ℕ} (hq : q < 2) (ho : o q = false) (w : ℕ → ℤ) (hS : S ∈ Leg R o) :
    mark n (7 + 3 * q) w S ∈ Leg R (Function.update o q true) := by
  refine leg_map _ _ (fun t ht b hb hl => ?_) hS
  rw [mark_code]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  have hi := mem_range.1 hi
  obtain ⟨h1, h2, h3, h4⟩ := legal_free hq ho hl
  obtain ⟨h7, h8, h9, h10⟩ := dig_add q hq t ht i hi h2
  refine single_mem_leg h7 hb ?_ _
  rw [legal_iff _ hq, Function.update_self, update_other hq, h8, h9, h10, h1, h3]
  exact ⟨slot_dig hi, h4⟩

theorem subst_code {t b : ℕ} (hb : b < 128) (q : ℕ) (v : Vect R) (h : dig q t = 0) :
    subst q v (.single (128 * t + b) (1 : R)) =
      mark 0 (7 + 3 * (1 - q)) v.w (delta (.single (128 * t + b) 1)) +
        ∑ i ∈ range 5, (v.w i : R) • op i false 7 0 (2 ^ i) 0 1
          (op (5 + q) true 7 0 0 (2 ^ (5 + q)) 1 (.single (128 * t + b) 1)) := by
  have h1 : tag (7 + 3 * q) 0 (.single (128 * t + b) (1 : R)) = .single (128 * t + b) 1 := by
    rw [tag_code hb, ite_eq_left h, zero_mul, Nat.sub_zero]
  rw [subst, LinearMap.add_apply, LinearMap.sum_apply, sum_eq_zero, zero_add, LinearMap.comp_apply,
    h1, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  · rfl
  · intro i _
    rw [LinearMap.smul_apply, tag_other hb (by omega), smul_zero]

theorem subst_digit {t b : ℕ} (hb : b < 128) {q i : ℕ} (hi : i < 5) (v : Vect R)
    (h : dig q t = i + 1) : subst q v (.single (128 * t + b) (1 : R)) =
      v.d i • .single (128 * (t - (i + 1) * 8 ^ q) + b) 1 := by
  rw [subst, LinearMap.add_apply, LinearMap.sum_apply, sum_eq_single i, LinearMap.comp_apply,
    tag_other hb (i := 0) (by omega), map_zero, add_zero, LinearMap.smul_apply, tag_code hb,
    ite_eq_left h]
  · intro j _ hj
    rw [LinearMap.smul_apply, tag_other hb (by omega), smul_zero]
  · exact fun h1 => absurd (mem_range.2 hi) h1

theorem grade_le : ∀ b < 128, grade b ≤ 7 := by decide +kernel

theorem op_bit {t b j : ℕ} (hb : b < 128) (hj : j < 7) (h : b.testBit j = true) :
    op j true 7 0 0 (2 ^ j) 1 (.single (128 * t + b) (1 : R)) =
      (-1 : R) ^ above b j • .single (128 * t + (b - 2 ^ j)) 1 := by
  have h1 := bit_sub j hj b hb h
  rw [op, lift_single, one_smul, testBit_code hb hj, grade_code hb, above_code hb,
    ite_eq_left ⟨h, grade_le b hb⟩, zero_add, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one,
    show 128 * t + b + 0 - 2 ^ j = 128 * t + (b - 2 ^ j) by omega]

theorem op_no_bit {t b j : ℕ} (hb : b < 128) (hj : j < 7) (h : b.testBit j = false) :
    op j true 7 0 0 (2 ^ j) 1 (.single (128 * t + b) (1 : R)) = 0 := by
  rw [op, lift_single, one_smul, testBit_code hb hj, h, ite_eq_right (by simp)]

/-- **The closed index does not occur any more.** -/
theorem leg_subst {q : ℕ} (hq : q < 2) (ho : o q = true) (v : Vect R) (hS : S ∈ Leg R o) :
    subst q v S ∈ Leg R (Function.update o q false) := by
  refine leg_map _ _ (fun t ht b hb hl => ?_) hS
  rcases legal_open hq ho hl with ⟨h, h1, h2⟩ | ⟨h, h2, h1⟩ | ⟨h, h2, i, hi, h1⟩
  · rw [subst_code hb q v h1, delta_code hb, h2, ite_eq_right (by simp), map_zero, zero_add,
      op_bit hb (by omega) h]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hi := mem_range.1 hi
    have hb' := sub_lt_code hb (2 ^ (5 + q))
    refine leg_op hb' (by omega) fun h3 => ?_
    refine ⟨t, ht, _, bit_add i (by omega) _ hb' h3, code_add _ _ _,
      legal_congr (legal_bit hq hb hl h h1 h2)
        ((bits_other i (by omega) _ hb' 5 (by omega)).1 ⟨by omega, h3⟩)
          ((bits_other i (by omega) _ hb' 6 (by omega)).1 ⟨by omega, h3⟩)⟩
  · obtain ⟨h3, -, h4⟩ := legal_delta hq ht hl h2
    rw [subst_code hb q v h1, delta_code hb, h2, ite_eq_left rfl, op_no_bit hb (by omega) h]
    simp only [map_zero, smul_zero, sum_const_zero, add_zero]
    have h5 := leg_mark (R := R) 0 (q := 1 - q) (by omega) (Function.update_self ..) v.w
      (single_mem_leg ((Nat.sub_le _ _).trans_lt ht) hb h4 1)
    rwa [update_delta hq h3] at h5
  · rw [subst_digit hb hi v h1]
    exact Submodule.smul_mem _ _ (single_mem_leg ((Nat.sub_le _ _).trans_lt ht) hb
      (legal_dig hq ht hl hi h h1 h2) 1)

/-! ### The values -/

variable {D : ℕ} {A : Type*} [Ring A] [Algebra R A] {G : Gammas R A D} [Invertible (2 : R)]
  {V : ℕ → Fin D → R} (β : ℕ → Fin D)

theorem val_mark_code {t b n q : ℕ} (hq : q < 2) (ht : t < 128) (hb : b < 128) (h : dig q t = 0)
    {w : ℕ → ℤ} {u : Fin D → R} (hu : u = ∑ i ∈ range 5, (w i : R) • V i) :
    val G V β (mark n (7 + 3 * q) w (.single (128 * t + b) 1)) =
      ((-1) ^ n * u (β q)) • val G V β (.single (128 * t + b) 1) := by
  rw [mark_code, map_sum, val_single G V β hb, one_mul, hu, Finset.sum_apply, mul_sum, sum_smul]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul, val_single G V β hb, one_mul, tagVal_dig V β hq ht h (mem_range.1 hi), smul_smul,
    smul_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  ring

/-- **The step `mark` is the product with a component of the vector.** -/
theorem val_mark {n q : ℕ} (hq : q < 2) (ho : o q = false) {w : ℕ → ℤ} {u : Fin D → R}
    (hu : u = ∑ i ∈ range 5, (w i : R) • V i) (hS : S ∈ Leg R o) :
    val G V β (mark n (7 + 3 * q) w S) = ((-1) ^ n * u (β q)) • val G V β S := by
  have h := leg_map (⊥ : Submodule R A) (val G V β ∘ₗ mark n (7 + 3 * q) w -
    ((-1) ^ n * u (β q)) • val G V β) (fun t ht b hb hl => ?_) hS
  · rwa [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h
  · rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
    exact val_mark_code β hq ht hb (legal_free hq ho hl).2.1 hu

/-- A generator in place of the matrix of the index. -/
theorem val_op {t b i : ℕ} (hi : i < 5) (hb : b < 128) :
    val G V β (op i false 7 0 (2 ^ i) 0 1 (.single (128 * t + b) 1)) =
      tagVal V β t • G.blade (blade (vecs V β) b * vec (V i)) := by
  have h0 : V i = vecs V β i := by rw [vecs, ite_eq_left hi]
  rw [op, lift_single, one_smul, testBit_code hb (by omega), grade_code hb, above_code hb, h0,
    blade_mul_vec _ (by omega) hb]
  rcases h : b.testBit i with _ | _
  · rw [ite_eq_left ⟨rfl, grade_le b hb⟩, ite_eq_right (by simp), code_add,
      val_single G V β (bit_add i (by omega) b hb h), map_smul, smul_smul]
    congr 1
    ring
  · rw [ite_eq_right (by simp), ite_eq_left rfl, map_zero, map_zero, smul_zero]

/-- **The step `subst` is the product with a component of the vector, summed over the index.** -/
theorem val_subst {q : ℕ} (hq : q < 2) (ho : o q = true) {v : Vect R} {u : Fin D → R}
    (hu : IsVect V v u) (hS : S ∈ Leg R o) :
    val G V β (subst q v S) = ∑ a, u a • val G V (Function.update β q a) S := by
  have h := leg_map (⊥ : Submodule R A) (val G V β ∘ₗ subst q v -
    ∑ a, u a • val G V (Function.update β q a)) (fun t ht b hb hl => ?_) hS
  · rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.sum_apply] at h
    exact h
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.sum_apply]
  change val G V β (subst q v (.single (128 * t + b) 1)) =
    ∑ a, u a • val G V (Function.update β q a) (.single (128 * t + b) 1)
  rcases legal_open hq ho hl with ⟨h, h1, h2⟩ | ⟨h, h2, h1⟩ | ⟨h, h2, i, hi, h1⟩
  · have hb' := sub_lt_code hb (2 ^ (5 + q))
    have h3 (a : Fin D) : val G V (Function.update β q a) (.single (128 * t + b) 1) =
        ((-1) ^ above b (5 + q) * tagVal V β t) •
          G.blade (blade (vecs V β) (b - 2 ^ (5 + q)) * vec (Pi.single a 1)) := by
      rw [val_single G V _ hb, one_mul, tagVal_update β hq h1 h2,
        blade_eq_mul_vec _ (by omega) hb h, vecs_self,
        blade_update β ((bits_same (5 + q) (by omega) b hb).2 h), map_smul, smul_smul, mul_comm]
    rw [subst_code hb q v h1, delta_code hb, h2, ite_eq_right (by simp), map_zero, zero_add,
      op_bit hb (by omega) h, map_sum]
    simp only [map_smul, h3]
    rw [sum_congr rfl fun i hi => by rw [val_op β (mem_range.1 hi) hb']]
    have h4 : ∑ a, u a • G.blade (blade (vecs V β) (b - 2 ^ (5 + q)) * vec (Pi.single a 1)) =
        ∑ i ∈ range 5, (v.w i : R) •
          G.blade (blade (vecs V β) (b - 2 ^ (5 + q)) * vec (V i)) := by
      simp only [← map_smul, ← mul_smul_comm, ← map_sum, ← mul_sum]
      rw [show ∑ a, u a • (Pi.single a 1 : Fin D → R) = u from (pi_eq_sum_univ' u).symm, ← hu.comp]
    simp only [smul_comm (u _), ← smul_sum]
    rw [h4, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [smul_smul]
    congr 1
    ring
  · obtain ⟨h3, -, h4⟩ := legal_delta hq ht hl h2
    have ht' : t - 64 < 128 := (Nat.sub_le _ _).trans_lt ht
    obtain ⟨h6, h7, h8⟩ := delta_sub t ht h2
    have h9 : dig q (t - 64) = 0 := by
      rw [← h1]
      interval_cases q
      · exact h7
      · exact h8
    have h9' : dig (1 - q) (t - 64) = 0 :=
      (legal_free (q := 1 - q) (by omega) (Function.update_self ..) h4).2.1
    have h10 (a) : tagVal V (Function.update β q a) t =
        (if a = β (1 - q) then 1 else 0) * tagVal V β (t - 64) := by
      have h11 := tagVal_delta V (Function.update β q a) hq ht' h6
      rwa [Nat.sub_add_cancel (Nat.ge_two_pow_of_testBit h2 : 64 ≤ t), Function.update_self,
        Function.update_of_ne (by omega), tagVal_update β hq h9 h6] at h11
    rw [subst_code hb q v h1, delta_code hb, h2, ite_eq_left rfl, op_no_bit hb (by omega) h]
    simp only [map_zero, smul_zero, sum_const_zero, add_zero]
    rw [val_mark_code β (by omega) ht' hb h9' hu.comp, pow_zero, one_mul,
      sum_eq_single (β (1 - q))]
    · rw [val_single G V _ hb, val_single G V _ hb, h10, ite_eq_left rfl, one_mul, one_mul,
        blade_update β h]
    · intro a _ ha
      rw [val_single G V _ hb, h10, ite_eq_right ha, zero_mul, mul_zero, zero_smul, smul_zero]
    · exact fun h11 => absurd (mem_univ _) h11
  · have ht' : t - (i + 1) * 8 ^ q < 128 := (Nat.sub_le _ _).trans_lt ht
    obtain ⟨h4, h5⟩ := dig_sub q hq t ht i hi h1
    have h6 (a) : tagVal V (Function.update β q a) t =
        V i a * tagVal V β (t - (i + 1) * 8 ^ q) := by
      have h7 := tagVal_dig V (Function.update β q a) hq ht' h5 hi
      rwa [Nat.sub_add_cancel h4, Function.update_self, tagVal_update β hq h5
        (by rw [dig_sub₃ q hq t ht i hi h1, h2])] at h7
    rw [subst_digit hb hi v h1, map_smul, val_single G V β hb, one_mul, hu.prod i hi, sum_smul]
    refine sum_congr rfl fun a _ => ?_
    rw [val_single G V _ hb, h6, one_mul, blade_update β h, smul_smul, smul_smul, mul_assoc]

end QED.FourLoop.TraceBlade.Code

end
