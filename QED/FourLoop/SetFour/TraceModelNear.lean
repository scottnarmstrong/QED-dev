/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceModelStep
public import Mathlib.LinearAlgebra.SModEq.Basic

/-!
# The steps of the trace program are products of matrices

For legal states and an even number of directions, modulo matrices that do not contribute to the
trace if at most `g` vectors follow:

* `near_vect`: the step `vect` is the product with a slashed vector;
* `near_gam`: the step `gam` is the product with the matrix of an index, which is opened;
* `near_close`: the step `close` is the product with the matrix of an open index, summed over it;
* `near_cut`: the step `cut`; `val_around`: the step `around`, which is exact;
* `leg_vect`, `leg_gam`, `leg_close`, `leg_cut`, `leg_around`: the states stay legal.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.FourLoop.TraceModel (State Vect grade above lift op dot tagged vect gam close direct delta
  around)

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] {G : Gammas R A D}
  [Invertible (2 : R)] {τ : A →ₗ[R] R} {V : ℕ → Fin D → R} (β : ℕ → Fin D)

/-- The data `v` of the program belong to the vector `u`: `u` has the components `v.w` in the
generators, and the scalar products `v.d` with them. -/
structure IsVect (V : ℕ → Fin D → R) (v : Vect R) (u : Fin D → R) : Prop where
  comp : u = ∑ i ∈ range 5, (v.w i : R) • V i
  prod : ∀ j < 5, v.d j = ∑ a, u a * V j a

/-! ### Legal codes -/

theorem slot_bit {o δ : Bool} {d : ℕ} (h : slot o true d δ = true) :
    o = true ∧ d = 0 ∧ δ = false := by
  cases o <;> cases δ <;> simp_all [slot]

theorem slot_closed {bit δ : Bool} {d : ℕ} (h : slot false bit d δ = true) :
    bit = false ∧ d = 0 ∧ δ = false := by
  cases bit <;> cases δ <;> simp_all [slot]

theorem slot_open {δ : Bool} {d : ℕ} (h : slot true false d δ = true) :
    (δ = true ∧ d = 0) ∨ (δ = false ∧ ∃ i < 5, d = i + 1) := by
  cases δ
  · right
    simp [slot] at h
    exact ⟨rfl, d - 1, by omega, by omega⟩
  · left
    simp_all [slot]

theorem slot_dig {i : ℕ} (hi : i < 5) : slot true false (i + 1) false = true := by
  simp [slot]
  omega

theorem code_add (t b x : ℕ) : 128 * t + b + x - 0 = 128 * t + (b + x) := by omega

theorem code_sub {b x : ℕ} (h : x ≤ b) (t s : ℕ) :
    128 * t + b + 128 * s - x = 128 * (t + s) + (b - x) := by omega

theorem sub_lt_code {b : ℕ} (hb : b < 128) (x : ℕ) : b - x < 128 := (Nat.sub_le _ _).trans_lt hb

theorem pow_tag (q i : ℕ) : i * 2 ^ (7 + 3 * q) = 128 * (i * 8 ^ q) := by
  rw [pow_add, pow_mul]
  norm_num
  ring

theorem delta_both {q t : ℕ} (hq : q < 2) (ht : t < 128) (h : t.testBit 6 = false) :
    dig q (t + 64) = dig q t ∧ dig (1 - q) (t + 64) = dig (1 - q) t := by
  obtain ⟨-, -, h2, h3⟩ := delta_add t ht h
  interval_cases q
  · exact ⟨h2, h3⟩
  · exact ⟨h3, h2⟩

omit [Invertible (2 : R)] in
theorem sum_mul_single (u : Fin D → R) (c : Fin D) :
    ∑ a, u a * (Pi.single c 1 : Fin D → R) a = u c := by
  simp [Pi.single_apply]

/-- A change of the bits below `5` keeps a code legal. -/
theorem legal_congr {o : ℕ → Bool} {t b b' : ℕ} (h : Legal o t b = true)
    (h5 : b'.testBit 5 = b.testBit 5) (h6 : b'.testBit 6 = b.testBit 6) : Legal o t b' = true := by
  rw [Legal, h5, h6]
  exact h

section Leg

variable {o : ℕ → Bool} {S : State R}

omit [Invertible (2 : R)] in
theorem leg_wedge (g n : ℕ) {i : ℕ} (hi : i < 5) (hS : S ∈ Leg R o) :
    TraceModel.wedge g n i S ∈ Leg R o := by
  rw [TraceModel.wedge]
  split_ifs
  · exact Submodule.zero_mem _
  refine leg_map _ _ (fun t ht b hb hl => leg_op hb (by omega) fun h => ?_) hS
  exact ⟨t, ht, b + 2 ^ i, bit_add i (by omega) b hb h, code_add _ _ _, legal_congr hl
    ((bits_other i (by omega) b hb 5 (by omega)).1 ⟨by omega, h⟩)
    ((bits_other i (by omega) b hb 6 (by omega)).1 ⟨by omega, h⟩)⟩

omit [Invertible (2 : R)] in
theorem leg_dot (g n : ℕ) {j : ℕ} (hj : j < 5) (d : R) (hS : S ∈ Leg R o) :
    dot g n j d S ∈ Leg R o := by
  refine leg_map _ _ (fun t ht b hb hl => leg_op hb (by omega) fun h => ?_) hS
  have h1 := bit_sub j (by omega) b hb h
  exact ⟨t, ht, b - 2 ^ j, sub_lt_code hb _, code_sub h1 t 0, legal_congr hl
    ((bits_other j (by omega) b hb 5 (by omega)).2 ⟨by omega, h⟩)
    ((bits_other j (by omega) b hb 6 (by omega)).2 ⟨by omega, h⟩)⟩

omit [Invertible (2 : R)] in
theorem leg_tagged (g n : ℕ) {q i : ℕ} (hq : q < 2) (hi : i < 5) (hS : S ∈ Leg R o) :
    tagged g n (5 + q) i (7 + 3 * q) S ∈ Leg R o := by
  refine leg_map _ _ (fun t ht b hb hl => leg_op hb (by omega) fun h => ?_) hS
  have h1 := bit_sub (5 + q) (by omega) b hb h
  obtain ⟨h2, h3⟩ := (legal_iff o hq t b).mp hl
  rw [h] at h2
  obtain ⟨h4, h5, h6⟩ := slot_bit h2
  obtain ⟨h7, h8, h9, h10⟩ := dig_add q hq t ht i hi h5
  refine ⟨t + (i + 1) * 8 ^ q, h7, b - 2 ^ (5 + q), sub_lt_code hb _,
    by rw [pow_tag]; exact code_sub h1 _ _, ?_⟩
  rw [legal_iff o hq, h8, h9, h10, (bits_same (5 + q) (by omega) b hb).2 h,
    (bits_other (5 + q) (by omega) b hb (5 + (1 - q)) (by omega)).2 ⟨by omega, h⟩, h4, h6]
  exact ⟨slot_dig hi, by rw [← h6]; exact h3⟩

omit [Invertible (2 : R)] in
/-- **The product with a vector keeps a state legal.** -/
theorem leg_vect (g n : ℕ) (v : Vect R) (hS : S ∈ Leg R o) : vect g n v S ∈ Leg R o := by
  simp only [vect, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun j hj => leg_dot g n (mem_range.mp hj) _ hS)
  have hi := mem_range.mp hi
  exact Submodule.add_mem _ (Submodule.add_mem _ (leg_wedge g n hi hS)
    (leg_tagged g n (q := 0) (by omega) hi hS)) (leg_tagged g n (q := 1) (by omega) hi hS)

theorem legal_free {q t b : ℕ} (hq : q < 2) (ho : o q = false) (hl : Legal o t b = true) :
    b.testBit (5 + q) = false ∧ dig q t = 0 ∧ t.testBit 6 = false ∧
      slot (o (1 - q)) (b.testBit (5 + (1 - q))) (dig (1 - q) t) false = true := by
  obtain ⟨h2, h3⟩ := (legal_iff o hq t b).mp hl
  rw [ho] at h2
  obtain ⟨h4, h5, h6⟩ := slot_closed h2
  exact ⟨h4, h5, h6, h6 ▸ h3⟩

theorem update_other {q : ℕ} (hq : q < 2) : Function.update o q true (1 - q) = o (1 - q) :=
  Function.update_of_ne (by omega) _ _

omit [Invertible (2 : R)] in
theorem leg_gam_wedge (g : ℕ) {q : ℕ} (hq : q < 2) (ho : o q = false) (hS : S ∈ Leg R o) :
    TraceModel.wedge g 0 (5 + q) S ∈ Leg R (Function.update o q true) := by
  rw [TraceModel.wedge]
  split_ifs
  · exact Submodule.zero_mem _
  refine leg_map _ _ (fun t ht b hb hl => leg_op hb (by omega) fun h => ?_) hS
  obtain ⟨h1, h2, h3, h4⟩ := legal_free hq ho hl
  refine ⟨t, ht, b + 2 ^ (5 + q), bit_add _ (by omega) b hb h, code_add _ _ _, ?_⟩
  rw [legal_iff _ hq, h2, h3, update_other hq, Function.update_self,
    (bits_same (5 + q) (by omega) b hb).1 h,
    (bits_other (5 + q) (by omega) b hb (5 + (1 - q)) (by omega)).1 ⟨by omega, h⟩]
  exact ⟨rfl, h4⟩

omit [Invertible (2 : R)] in
theorem leg_gam_tagged (g : ℕ) {q i : ℕ} (hq : q < 2) (hi : i < 5) (ho : o q = false)
    (hS : S ∈ Leg R o) : tagged g 0 i i (7 + 3 * q) S ∈ Leg R (Function.update o q true) := by
  rw [tagged]
  refine leg_map _ _ (fun t ht b hb hl => leg_op hb (by omega) fun h => ?_) hS
  obtain ⟨h1, h2, h3, h4⟩ := legal_free hq ho hl
  have h5 := bit_sub i (by omega) b hb h
  obtain ⟨h7, h8, h9, h10⟩ := dig_add q hq t ht i hi h2
  refine ⟨t + (i + 1) * 8 ^ q, h7, b - 2 ^ i, sub_lt_code hb _,
    by rw [pow_tag]; exact code_sub h5 _ _, ?_⟩
  rw [legal_iff _ hq, h8, h9, h10, h3, update_other hq, Function.update_self,
    (bits_other i (by omega) b hb (5 + q) (by omega)).2 ⟨by omega, h⟩, h1,
    (bits_other i (by omega) b hb (5 + (1 - q)) (by omega)).2 ⟨by omega, h⟩]
  exact ⟨slot_dig hi, h4⟩

omit [Invertible (2 : R)] in
theorem leg_gam_delta (g : ℕ) {q p : ℕ} (hq : q < 2) (hp : p < 2) (ho : o q = false)
    (hS : S ∈ Leg R o) :
    op (5 + p) true (g + 1) 1 (128 * 64) (2 ^ (5 + p)) 1 S ∈
      Leg R (Function.update o q true) := by
  refine leg_map _ _ (fun t ht b hb hl => leg_op hb (by omega) fun h => ?_) hS
  obtain ⟨h1, h2, h3, h4⟩ := legal_free hq ho hl
  have hpq : p = 1 - q := by
    rcases eq_or_ne p q with rfl | h
    · rw [h1] at h; exact absurd h (by simp)
    · omega
  have h5 := bit_sub (5 + p) (by omega) b hb h
  rw [← hpq, h] at h4
  obtain ⟨h6, h7, -⟩ := slot_bit h4
  obtain ⟨h8, h9, h10, h11⟩ := delta_add t ht h3
  have h12 := delta_both hq ht h3
  rw [h2, ← hpq, h7] at h12
  refine ⟨t + 64, h8, b - 2 ^ (5 + p), sub_lt_code hb _, code_sub h5 t 64, ?_⟩
  rw [legal_iff _ hq, h9, h12.1, update_other hq, ← hpq, h12.2, h6, Function.update_self,
    (bits_same (5 + p) (by omega) b hb).2 h,
    (bits_other (5 + p) (by omega) b hb (5 + q) (by omega)).2 ⟨by omega, h⟩, h1]
  exact ⟨rfl, rfl⟩

omit [Invertible (2 : R)] in
theorem gam_apply (g q : ℕ) (S : State R) : gam g q S = TraceModel.wedge g 0 (5 + q) S +
    ∑ i ∈ range 5, tagged g 0 i i (7 + 3 * q) S +
      op (5 + 0) true (g + 1) 1 (128 * 64) (2 ^ (5 + 0)) 1 S +
        op (5 + 1) true (g + 1) 1 (128 * 64) (2 ^ (5 + 1)) 1 S := by
  simp only [gam, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

omit [Invertible (2 : R)] in
/-- **A new index is open.** -/
theorem leg_gam (g : ℕ) {q : ℕ} (hq : q < 2) (ho : o q = false) (hS : S ∈ Leg R o) :
    gam g q S ∈ Leg R (Function.update o q true) := by
  rw [gam_apply]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (leg_gam_wedge g hq ho hS)
    (Submodule.sum_mem _ fun i hi => leg_gam_tagged g hq (mem_range.mp hi) ho hS))
    (leg_gam_delta g hq (by omega) ho hS)) (leg_gam_delta g hq (by omega) ho hS)

omit [Invertible (2 : R)] in
theorem leg_cut (g : ℕ) (hS : S ∈ Leg R o) : TraceModel.cut g S ∈ Leg R o := by
  refine leg_map _ _ (fun t ht b hb hl => ?_) hS
  rw [TraceModel.cut, lift_single, one_smul]
  split_ifs
  · exact single_mem_leg ht hb hl 1
  · exact Submodule.zero_mem _

omit [Invertible (2 : R)] in
theorem leg_around (dim : R) (hS : S ∈ Leg R o) : around dim S ∈ Leg R o := by
  refine leg_map _ _ (fun t ht b hb hl => ?_) hS
  rw [around, lift_single, one_smul]
  exact single_mem_leg ht hb hl _

end Leg

/-! ### The steps for a vector and for a new index -/

section Near

variable [IsDomain R] [CharZero R] (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x))
  {o : ℕ → Bool} {S : State R}

/-- The contraction of the factor `j` of the blade `b` with the vector `u`. -/
noncomputable def contr (G : Gammas R A D) (V : ℕ → Fin D → R) (β : ℕ → Fin D) (n t b : ℕ)
    (u : Fin D → R) (j : ℕ) : A :=
  if b.testBit j then ((-1) ^ (n + 1 + above b j) * (∑ a, u a * vecs V β j a) * tagVal V β t) •
    G.blade (blade (vecs V β) (b - 2 ^ j)) else 0

omit [IsDomain R] [CharZero R] in
/-- The product of a blade with tags with a slashed vector. -/
theorem code_mul {t b : ℕ} (hb : b < 128) (n : ℕ) (u : Fin D → R) :
    (-1 : R) ^ n • (val G V β (.single (128 * t + b) 1) * G.slash u) =
      ((-1) ^ n * tagVal V β t) • G.blade (blade (vecs V β) b * vec u) +
        ∑ j ∈ range 7, contr G V β n t b u j := by
  rw [val_single G V β hb, one_mul, smul_mul_assoc, blade_mul _ G hb, smul_smul, smul_add,
    smul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [contr]
  split_ifs
  · rw [smul_smul]
    congr 1
    ring
  · rw [smul_zero]

include hD hτ

theorem near_sub' {g n j s t b : ℕ} (hj : j < 7) (hb : b < 128) (d : R) {u : Fin D → R}
    (h : b.testBit j = true →
      d * tagVal V β (t + s) = (∑ a, u a * vecs V β j a) * tagVal V β t) :
    val G V β (op j true (g + 1) (n + 1) (128 * s) (2 ^ j) d (.single (128 * t + b) 1)) ≡
      contr G V β n t b u j [SMOD Null G τ g] := by
  rw [SModEq.sub_mem]
  have h1 := near_sub (G := G) V β hD hτ (g := g) (n := n + 1) (s := s) (t := t) hj hb d 1
  convert h1 using 2
  rw [contr]
  split_ifs with h2
  · congr 1
    rw [mul_assoc, ← h h2]
    ring
  · rfl

/-- **The step `vect` is the product with a slashed vector.** -/
theorem near_vect (g n : ℕ) {v : Vect R} {u : Fin D → R} (hu : IsVect V v u)
    (hS : S ∈ Leg R o) : val G V β (vect g n v S) ≡
      (-1 : R) ^ n • (val G V β S * G.slash u) [SMOD Null G τ g] := by
  rw [SModEq.sub_mem]
  refine leg_map (Null G τ g) (val G V β ∘ₗ vect g n v -
    (-1 : R) ^ n • LinearMap.mulRight R (G.slash u) ∘ₗ val G V β) (fun t ht b hb hl => ?_) hS
  change val G V β (vect g n v (.single (128 * t + b) 1)) -
    (-1 : R) ^ n • (val G V β (.single (128 * t + b) 1) * G.slash u) ∈ _
  rw [← SModEq.sub_mem, code_mul β hb]
  have h1 (i) (hi : i ∈ range 5) :
      val G V β (TraceModel.wedge g n i (.single (128 * t + b) 1)) ≡
        ((-1) ^ n * tagVal V β t) • G.blade (blade (vecs V β) b * vec (V i))
          [SMOD Null G τ g] := by
    have h := near_add (G := G) V β hD hτ (g := g) (n := n) (t := t) (i := i)
      (by have := mem_range.mp hi; omega) hb 1
    rw [one_mul, vecs, ite_eq_left (mem_range.mp hi)] at h
    exact SModEq.sub_mem.mpr h
  have h2 (q) (hq : q < 2) (i) (hi : i ∈ range 5) :
      val G V β (tagged g n (5 + q) i (7 + 3 * q) (.single (128 * t + b) 1)) ≡
        contr G V β n t b (V i) (5 + q) [SMOD Null G τ g] := by
    rw [tagged, pow_tag]
    refine near_sub' β hD hτ (by omega) hb 1 fun h => ?_
    have h3 := ((legal_iff o hq t b).mp hl).1
    rw [h] at h3
    rw [one_mul, tagVal_dig V β hq ht (slot_bit h3).2.1 (mem_range.mp hi), vecs,
      ite_eq_right (by omega), Nat.add_sub_cancel_left, sum_mul_single]
  have h3 (j) (hj : j ∈ range 5) : val G V β (dot g n j (v.d j) (.single (128 * t + b) 1)) ≡
      contr G V β n t b u j [SMOD Null G τ g] := by
    have hj := mem_range.mp hj
    have h := near_sub' (G := G) (V := V) β hD hτ (g := g) (n := n) (s := 0) (t := t) (b := b)
      (j := j) (by omega) hb (v.d j) (u := u) fun _ => by
        rw [hu.prod j hj, vecs, ite_eq_left hj, add_zero]
    exact h
  have h4 : val G V β (vect g n v (.single (128 * t + b) 1)) =
      ∑ i ∈ range 5, (v.w i : R) • (val G V β (TraceModel.wedge g n i (.single (128 * t + b) 1)) +
        val G V β (tagged g n (5 + 0) i (7 + 3 * 0) (.single (128 * t + b) 1)) +
        val G V β (tagged g n (5 + 1) i (7 + 3 * 1) (.single (128 * t + b) 1))) +
      ∑ j ∈ range 5, val G V β (dot g n j (v.d j) (.single (128 * t + b) 1)) := by
    simp only [vect, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add,
      map_sum, map_smul]
  rw [h4]
  refine ((SModEq.sum fun i hi => (((h1 i hi).add (h2 0 (by omega) i hi)).add
    (h2 1 (by omega) i hi)).smul _).add (SModEq.sum h3)).trans ?_
  have h5 (q) : ∑ i ∈ range 5, (v.w i : R) • contr G V β n t b (V i) (5 + q) =
      contr G V β n t b u (5 + q) := by
    simp only [contr]
    split_ifs
    · simp only [smul_smul, ← sum_smul]
      congr 1
      have h6 (a) : u a = ∑ i ∈ range 5, (v.w i : R) * V i a := by
        rw [hu.comp, Finset.sum_apply]
        rfl
      simp only [h6, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      ring
    · simp only [smul_zero, sum_const_zero]
  have h7 : ∑ i ∈ range 5, (v.w i : R) • ((-1) ^ n * tagVal V β t) •
      G.blade (blade (vecs V β) b * vec (V i)) =
        ((-1) ^ n * tagVal V β t) • G.blade (blade (vecs V β) b * vec u) := by
    rw [hu.comp, vec, map_sum, mul_sum, map_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, mul_smul_comm, map_smul, smul_comm]
  simp only [smul_add, sum_add_distrib, h5, h7]
  rw [sum_range_succ _ 6, sum_range_succ _ 5]
  convert SModEq.rfl using 1
  abel

/-- **The step `gam` is the product with the matrix of an index.** -/
theorem near_gam (g : ℕ) {q : ℕ} (hq : q < 2) (ho : o q = false) (hS : S ∈ Leg R o) :
    val G V β (gam g q S) ≡ val G V β S * G.g (β q) [SMOD Null G τ g] := by
  rw [SModEq.sub_mem]
  refine leg_map (Null G τ g) (val G V β ∘ₗ gam g q -
    LinearMap.mulRight R (G.g (β q)) ∘ₗ val G V β) (fun t ht b hb hl => ?_) hS
  change val G V β (gam g q (.single (128 * t + b) 1)) -
    val G V β (.single (128 * t + b) 1) * G.g (β q) ∈ _
  obtain ⟨hl1, hl2⟩ := (legal_iff o hq t b).mp hl
  rw [ho] at hl1
  obtain ⟨l1, l2, l3⟩ := slot_closed hl1
  have h0 := code_mul (G := G) (V := V) β (t := t) hb 0 (Pi.single (β q) 1)
  rw [pow_zero, one_smul, one_mul, G.slash_single] at h0
  rw [← SModEq.sub_mem, h0]
  have h1 := near_add (G := G) V β hD hτ (g := g) (n := 0) (t := t) (i := 5 + q) (by omega) hb 1
  rw [pow_zero, one_mul, one_mul] at h1
  have hv : vecs V β (5 + q) = Pi.single (β q) 1 := by
    rw [vecs, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [hv] at h1
  have h2 (i) (hi : i ∈ range 5) :
      val G V β (tagged g 0 i i (7 + 3 * q) (.single (128 * t + b) 1)) ≡
        contr G V β 0 t b (Pi.single (β q) 1) i [SMOD Null G τ g] := by
    have hi := mem_range.mp hi
    rw [tagged, pow_tag]
    refine near_sub' β hD hτ (by omega) hb 1 fun _ => ?_
    rw [one_mul, tagVal_dig V β hq ht l2 hi, vecs, ite_eq_left hi]
    simp only [mul_comm _ (V i _), sum_mul_single]
  have h3 (p) (hp : p < 2) :
      val G V β (op (5 + p) true (g + 1) (0 + 1) (128 * 64) (2 ^ (5 + p)) 1
        (.single (128 * t + b) 1)) ≡
          contr G V β 0 t b (Pi.single (β q) 1) (5 + p) [SMOD Null G τ g] := by
    refine near_sub' β hD hτ (by omega) hb 1 fun h => ?_
    have hpq : p = 1 - q := by
      rcases eq_or_ne p q with rfl | h'
      · rw [l1] at h; exact absurd h (by simp)
      · omega
    have hv' : vecs V β (5 + p) = Pi.single (β (1 - q)) 1 := by
      rw [vecs, ite_eq_right (by omega), Nat.add_sub_cancel_left, hpq]
    rw [one_mul, tagVal_delta V β hq ht l3, hv', sum_mul_single, Pi.single_apply]
    simp only [eq_comm]
  have h4 : val G V β (gam g q (.single (128 * t + b) 1)) =
      val G V β (TraceModel.wedge g 0 (5 + q) (.single (128 * t + b) 1)) +
        ∑ i ∈ range 5, val G V β (tagged g 0 i i (7 + 3 * q) (.single (128 * t + b) 1)) +
        val G V β (op (5 + 0) true (g + 1) (0 + 1) (128 * 64) (2 ^ (5 + 0)) 1
          (.single (128 * t + b) 1)) +
        val G V β (op (5 + 1) true (g + 1) (0 + 1) (128 * 64) (2 ^ (5 + 1)) 1
          (.single (128 * t + b) 1)) := by
    simp only [gam, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum]
    rfl
  rw [h4]
  refine ((((SModEq.sub_mem.mpr h1).add (SModEq.sum h2)).add (h3 0 (by omega))).add
    (h3 1 (by omega))).trans ?_
  rw [sum_range_succ _ 6, sum_range_succ _ 5]
  convert SModEq.rfl using 1
  abel

/-- **The blades of high grade do not contribute.** -/
theorem near_cut (g : ℕ) (hS : S ∈ Leg R o) :
    val G V β (TraceModel.cut g S) ≡ val G V β S [SMOD Null G τ g] := by
  rw [SModEq.sub_mem]
  refine leg_map (Null G τ g) (val G V β ∘ₗ TraceModel.cut g - val G V β)
    (fun t ht b hb hl => ?_) hS
  change val G V β (TraceModel.cut g (.single (128 * t + b) 1)) -
    val G V β (.single (128 * t + b) 1) ∈ _
  rw [TraceModel.cut, lift_single, one_smul, grade_code hb]
  split_ifs with h
  · rw [sub_self]
    exact Submodule.zero_mem _
  · rw [map_zero, zero_sub, val_single G V β hb]
    exact neg_mem (Submodule.smul_mem _ _ (null_blade hD hτ _ hb (by omega)))

omit [IsDomain R] [CharZero R] hD hτ in
/-- **The step `around` is the sum over an index around the state.** -/
theorem val_around (hS : S ∈ Leg R o) :
    val G V β (around (D : R) S) = ∑ a, G.g a * val G V β S * G.g a := by
  have h := leg_map (⊥ : Submodule R A) (val G V β ∘ₗ around (D : R) -
    ∑ a, LinearMap.mulRight R (G.g a) ∘ₗ LinearMap.mulLeft R (G.g a) ∘ₗ val G V β)
    (fun t ht b hb hl => ?_) hS
  · rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.sum_apply] at h
    exact h
  · rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.sum_apply]
    change val G V β (around (D : R) (.single (128 * t + b) 1)) =
      ∑ a, G.g a * val G V β (.single (128 * t + b) 1) * G.g a
    rw [around, lift_single, one_smul, grade_code hb, val_single G V β hb, val_single G V β hb]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sum]
    rw [sum_around _ G hb, smul_smul, one_mul, mul_comm]

end Near

end QED.FourLoop.TraceBlade.Code

end
