/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceOps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The trace program: the steps on states

The second part of the proof that the program of `TraceKernel` computes the steps of `TraceModel`.

* `rmv_rel`: the product with a vector;
* `rgam_rel`: the product with the matrix of a new index;
* `rclose_rel`: the product with the matrix of an open index, summed over the index;
* `sig_rel`: the inner photon around a state.
-/

public section

open Finset
open QED.FourLoop.TraceKernel (Pol El Dot Vec)

namespace QED.FourLoop.TraceModel

variable {A : Type*} [CommRing A] {ad : ℕ → ℕ → ℕ} {sc : ℕ → ℕ → ℕ → ((ℕ → ℕ) → Pol) → Pol}
  {dm : ℕ → ℕ → ℕ → ℕ} {R : ℕ → A → Prop} {T : ℕ → ℕ → ℕ → A → Prop} {dim : A}
  {p q : Pol} {P Q : AddMonoidAlgebra A ℕ} {a b : El} {S S' : State (AddMonoidAlgebra A ℕ)}

theorem elRel_nil (h : ElRel R .nil S) : S = 0 := by cases h; rfl

/-- A recursion that changes each term, or leaves it out, is the linear map with these values. -/
theorem lift_rel {G : El → El} {f : ℕ → State (AddMonoidAlgebra A ℕ)} (h0 : G .nil = .nil)
    (h1 : ∀ c p t P, PolRel R p P → f c = 0 ∧ G (.cons c p t) = G t ∨
      ∃ s p' r, G (.cons c p t) = .cons s p' (G t) ∧ f c = .single s r ∧ PolRel R p' (r * P))
    (ha : ElRel R a S) : ElRel R (G a) (lift f S) := by
  induction ha with
  | nil => rw [h0, map_zero]; exact .nil
  | @cons s p P t S hp _ ih =>
    rw [map_add, lift_single]
    rcases h1 s p t P hp with ⟨e, e'⟩ | ⟨s', p', r, e, e', hr⟩
    · rw [e, e', smul_zero, zero_add]
      exact ih
    · rw [e, e', Finsupp.smul_single, smul_eq_mul, mul_comm]
      exact .cons hr ih

/-! ### Filters -/

/-- The codes with the bit `j`. -/
noncomputable def has (j : ℕ) : State (AddMonoidAlgebra A ℕ) →ₗ[AddMonoidAlgebra A ℕ]
    State (AddMonoidAlgebra A ℕ) := lift fun c => if c.testBit j then .single c 1 else 0

theorem hasA_rel (j : ℕ) (ha : ElRel R a S) : ElRel R (TraceKernel.hasA j a) (has j S) := by
  refine lift_rel rfl (fun c p t P hp => ?_) ha
  have e : TraceKernel.hasA j (.cons c p t) = Bool.rec (motive := fun _ => El)
      (TraceKernel.hasA j t) (.cons c p (TraceKernel.hasA j t))
        (Nat.beq (TraceKernel.bit c j) 1) := rfl
  rw [e, bit_eq]
  by_cases h : c.testBit j
  · simp only [ite_eq_left h]
    exact .inr ⟨c, p, 1, rfl, rfl, by rwa [one_mul]⟩
  · rw [ite_eq_right h, ite_eq_right h]
    exact .inl ⟨rfl, rfl⟩

theorem cutG_rel (g : ℕ) (ha : ElRel R a S) : ElRel R (TraceKernel.cutG g a) (cut g S) := by
  refine lift_rel rfl (fun c p t P hp => ?_) ha
  have e : TraceKernel.cutG g (.cons c p t) = Bool.rec (motive := fun _ => El)
      (TraceKernel.cutG g t) (.cons c p (TraceKernel.cutG g t))
        (Nat.ble (TraceKernel.grade c) g) := rfl
  rw [e, grade_eq]
  by_cases h : grade c ≤ g
  · rw [show Nat.ble (grade c) g = true by simpa using h]
    exact .inr ⟨c, p, 1, rfl, by rw [ite_eq_left h], by rwa [one_mul]⟩
  · rw [ble_false h]
    exact .inl ⟨by rw [ite_eq_right h], rfl⟩

theorem op_has (j g n x y : ℕ) (d : AddMonoidAlgebra A ℕ)
    (S : State (AddMonoidAlgebra A ℕ)) : op j true g n x y d (has j S) = op j true g n x y d S := by
  induction S using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | single c r =>
    rw [has, lift_single]
    split_ifs with h
    · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [smul_zero, map_zero, op, lift_single, ite_eq_right (by simp [h]), smul_zero]

/-- A branch that is taken only if the list is not empty. -/
theorem ite_nil_rel {G : El → El} {L : State (AddMonoidAlgebra A ℕ) →ₗ[AddMonoidAlgebra A ℕ]
    State (AddMonoidAlgebra A ℕ)} (hG : ElRel R a S → ElRel R (G a) (L S)) (ha : ElRel R a S) :
    ElRel R (TraceKernel.forceE a fun b =>
      El.rec (motive := fun _ => El) .nil (fun _ _ _ _ => G b) b) (L S) := by
  rw [forceE_eq]
  cases a with
  | nil => rw [elRel_nil ha, map_zero]; exact .nil
  | cons => exact hG ha

/-! ### Signs -/

theorem op_succ (i : ℕ) (v : Bool) (g n x y : ℕ) (d : AddMonoidAlgebra A ℕ) :
    op i v g (n + 1) x y d = -op i v g n x y d := by
  refine LinearMap.ext fun S => ?_
  rw [op_add, pow_one, LinearMap.smul_apply, LinearMap.neg_apply]
  exact neg_one_smul ℤ (op i v g n x y d S)

theorem wedge_succ (g n i : ℕ) (S : State (AddMonoidAlgebra A ℕ)) :
    wedge g (n + 1) i S = -wedge g n i S := by
  rw [wedge, wedge]
  split_ifs
  · rw [LinearMap.zero_apply, neg_zero]
  · rw [op_succ, LinearMap.neg_apply]

theorem tagged_succ (g n j i o : ℕ) (S : State (AddMonoidAlgebra A ℕ)) :
    tagged g (n + 1) j i o S = -tagged g n j i o S := by
  rw [tagged, tagged, op_succ, LinearMap.neg_apply]

/-! ### The steps -/

/-- **The product with a vector.** -/
theorem rmv_rel (h : Arith ad sc dm R T dim) {v : Vec} {u : Vect (AddMonoidAlgebra A ℕ)}
    (hv : VecRel T v u) (g n : ℕ) (ha : ElRel R a S) :
    ElRel R (TraceKernel.rmv ad sc g n v a) (vect g n u S) := by
  obtain ⟨w, d, rfl, hw, hd⟩ := hv.wt
  have hop : ∀ j < 7, ∀ o, ElRel R (TraceKernel.forceE (TraceKernel.hasA j a) fun b =>
      El.rec (motive := fun _ => El) .nil (fun _ _ _ _ => TraceKernel.sum5 ad fun i =>
        TraceKernel.force (TraceKernel.wt w i) fun x => Bool.rec (motive := fun _ => El)
          (TraceKernel.openA sc g (Nat.add n (Nat.shiftRight x 1)) j i o b) .nil (Nat.beq x 0)) b)
      (∑ i ∈ range 5, (u.w i : AddMonoidAlgebra A ℕ) • tagged g n j i o S) := by
    intro j hj o
    have e : ∑ i ∈ range 5, (u.w i : AddMonoidAlgebra A ℕ) • tagged g n j i o S =
        (∑ i ∈ range 5, (u.w i : AddMonoidAlgebra A ℕ) • tagged g n j i o) (has j S) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, tagged, op_has]
    rw [e]
    refine ite_nil_rel (G := fun b => TraceKernel.sum5 ad fun i =>
      TraceKernel.force (TraceKernel.wt w i) fun x => Bool.rec (motive := fun _ => El)
        (TraceKernel.openA sc g (Nat.add n (Nat.shiftRight x 1)) j i o b) .nil (Nat.beq x 0))
      (fun hb => ?_) (hasA_rel j ha)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact comps_rel h hw n (F := fun i n => tagged g n j i o (has j S))
      (fun i => tagged_succ ..) fun i _ n => openA_rel h g n hj i o hb
  have key := mergeE_rel h
    (mergeE_rel h
      (comps_rel h hw n (F := fun i n => wedge g n i S) (fun i => wedge_succ ..)
        fun i hi n => wedgeA_rel h g n (hi.trans (by norm_num)) ha)
      (sum5_rel h fun j hj => dotA_rel h g n (hj.trans (by norm_num)) (hd j hj) ha))
    (mergeE_rel h (hop 5 (by norm_num) 7) (hop 6 (by norm_num) 10))
  have e : vect g n u S = ∑ i ∈ range 5, (u.w i : AddMonoidAlgebra A ℕ) • wedge g n i S +
      ∑ j ∈ range 5, dot g n j (u.d j) S +
        (∑ i ∈ range 5, (u.w i : AddMonoidAlgebra A ℕ) • tagged g n 5 i 7 S +
          ∑ i ∈ range 5, (u.w i : AddMonoidAlgebra A ℕ) • tagged g n 6 i 10 S) := by
    simp only [vect, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_add,
      sum_add_distrib]
    abel
  rw [e]
  exact key

/-- **The product with the matrix of a new index.** -/
theorem rgam_rel (h : Arith ad sc dm R T dim) (g : ℕ) {q : ℕ} (hq : q < 2) (ha : ElRel R a S) :
    ElRel R (TraceKernel.rgam ad sc g q a) (gam g q S) := by
  have key := mergeE_rel h
    (mergeE_rel h (wedgeA_rel h g 0 (i := 5 + q) (by omega) ha)
      (sum5_rel h fun i hi => openA_rel h g 0 (j := i) (hi.trans (by norm_num)) i (7 + 3 * q) ha))
    (mergeE_rel h
      (opE_rel (i := 5) (v := true) (by norm_num) (g + 1) 1 8192 32
        (fun _ hm _ _ hp => by rw [mul_one]; exact one_rel h hm hp) ha)
      (opE_rel (i := 6) (v := true) (by norm_num) (g + 1) 1 8192 64
        (fun _ hm _ _ hp => by rw [mul_one]; exact one_rel h hm hp) ha))
  rw [gam]
  simp only [LinearMap.add_apply, LinearMap.sum_apply]
  rw [add_assoc]
  exact key

theorem land_one (n : ℕ) : Nat.land n 1 = n % 2 := Nat.and_one_is_mod n

/-- The codes without the summand `8192`. -/
theorem strip_rel (ha : ElRel R a S) : ElRel R (El.rec (motive := fun _ => El) .nil
    (fun c p _ ih => .cons (Nat.sub c 8192) p ih) (TraceKernel.hasA 13 a)) (delta S) := by
  refine lift_rel (G := fun a => El.rec (motive := fun _ => El) .nil
    (fun c p _ ih => .cons (Nat.sub c 8192) p ih) (TraceKernel.hasA 13 a)) rfl
      (fun c p t P hp => ?_) ha
  have e : TraceKernel.hasA 13 (.cons c p t) = Bool.rec (motive := fun _ => El)
      (TraceKernel.hasA 13 t) (.cons c p (TraceKernel.hasA 13 t))
        (Nat.beq (TraceKernel.bit c 13) 1) := rfl
  rw [e, bit_eq]
  by_cases h : c.testBit 13
  · rw [ite_eq_left h, ite_eq_left h]
    exact .inr ⟨c - 8192, p, 1, rfl, rfl, by rwa [one_mul]⟩
  · rw [ite_eq_right h, ite_eq_right h]
    exact .inl ⟨rfl, rfl⟩

/-- The program for `direct`. -/
noncomputable def directA (dm : ℕ → ℕ → ℕ → ℕ) (g q : ℕ) (a : El) : El :=
  El.rec (motive := fun _ => El) .nil (fun c p _ ih =>
    Bool.rec (motive := fun _ => El)
      (Bool.rec (motive := fun _ => El) ih
        (.cons (c - TraceKernel.two (5 + q)) (TraceKernel.sdim dm (Nat.land (1 +
          (TraceKernel.parT >>> (128 * (5 + q + 1))) >>> TraceKernel.bl c) 1)
            (TraceKernel.grade c - 1) p) ih) (Nat.ble (TraceKernel.grade c - 1) g))
      ih (Nat.beq (TraceKernel.bit c 13) 1)) a

/-- The sum over the index `q` if its matrix is a factor of the blade. -/
theorem direct_rel (h : Arith ad sc dm R T dim) (g : ℕ) {q : ℕ} (hq : q < 2) (ha : ElRel R a S) :
    ElRel R (directA dm g q a) (direct (.single 0 dim) g q S) := by
  refine lift_rel rfl (fun c p t P hp => ?_) ha
  have e : directA dm g q (.cons c p t) = Bool.rec (motive := fun _ => El)
      (Bool.rec (motive := fun _ => El) (directA dm g q t)
        (.cons (c - TraceKernel.two (5 + q)) (TraceKernel.sdim dm (Nat.land (1 +
          (TraceKernel.parT >>> (128 * (5 + q + 1))) >>> TraceKernel.bl c) 1)
            (TraceKernel.grade c - 1) p) (directA dm g q t)) (Nat.ble (TraceKernel.grade c - 1) g))
      (directA dm g q t) (Nat.beq (TraceKernel.bit c 13) 1) := rfl
  rw [e, bit_eq, grade_eq, two_eq]
  by_cases h1 : c.testBit 13
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact .inl ⟨rfl, rfl⟩
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : grade c - 1 ≤ g
  · rw [ite_eq_left h2, show Nat.ble (grade c - 1) g = true from Nat.ble_eq_true_of_le h2]
    refine .inr ⟨_, _, _, rfl, rfl, ?_⟩
    have h3 := sdim_rel h (n := Nat.land (1 + (TraceKernel.parT >>> (128 * (5 + q + 1))) >>>
      TraceKernel.bl c) 1) (by rw [land_one]; omega) (grade c - 1) hp
    have h4 : (-1 : AddMonoidAlgebra A ℕ) ^ Nat.land (1 +
        (TraceKernel.parT >>> (128 * (5 + q + 1))) >>> TraceKernel.bl c) 1 =
          (-1) ^ (1 + above c (5 + q)) := by
      rw [land_one, neg_one_pow_mod, pow_add, ← neg_one_pow_mod (_ >>> _), parT_eq c (by omega),
        neg_one_pow_mod, ← pow_add]
    rwa [h4] at h3
  · rw [ite_eq_right h2, ble_false h2]
    exact .inl ⟨rfl, rfl⟩

/-- **The product with the matrix of an open index**, summed over the index. -/
theorem rclose_rel (h : Arith ad sc dm R T dim) {basis : ℕ → Vec}
    {B : ℕ → Vect (AddMonoidAlgebra A ℕ)} (hB : ∀ i < 5, VecRel T (basis i) (B i)) (g : ℕ) {q : ℕ}
    (hq : q < 2) (ha : ElRel R a S) :
    ElRel R (TraceKernel.rclose ad sc dm basis g q a) (close (.single 0 dim) B g q S) := by
  have h0 := tagA_rel (7 + 3 * q) 0 ha
  have h1 : ElRel R _ ((gam g (1 - q)) (delta (tag (7 + 3 * q) 0 S))) :=
    rgam_rel h g (q := 1 - q) (by omega) (strip_rel h0)
  have h2 : ElRel R (TraceKernel.forceE (TraceKernel.hasA 13 (TraceKernel.tagA (7 + 3 * q) 0 a))
      fun b => El.rec (motive := fun _ => El) .nil (fun _ _ _ _ => TraceKernel.rgam ad sc g (1 - q)
        (El.rec (motive := fun _ => El) .nil (fun c p _ ih => .cons (Nat.sub c 8192) p ih) b)) b)
      ((gam g (1 - q)) (delta (tag (7 + 3 * q) 0 S))) := by
    rw [forceE_eq]
    have h3 := strip_rel h0
    revert h1 h3
    cases TraceKernel.hasA 13 (TraceKernel.tagA (7 + 3 * q) 0 a) with
    | nil => intro _ h3; rw [elRel_nil h3, map_zero]; exact .nil
    | cons => exact fun h1 _ => h1
  have key := mergeE_rel h
    (sum5_rel h (F := fun i => vect g 0 (B i) (tag (7 + 3 * q) (i + 1) S)) fun i hi =>
      ite_nil_rel (G := TraceKernel.rmv ad sc g 0 (basis i)) (rmv_rel h (hB i hi) g 0)
        (tagA_rel (7 + 3 * q) (i + 1) ha))
    (mergeE_rel h h2 (direct_rel h g hq h0))
  have e : TraceKernel.rclose ad sc dm basis g q a = TraceKernel.forceE
      (TraceKernel.tagA (7 + 3 * q) 0 a) fun b => TraceKernel.mergeE ad
        (TraceKernel.sum5 ad fun i => TraceKernel.forceE (TraceKernel.tagA (7 + 3 * q) (i + 1) a)
          fun b => El.rec (motive := fun _ => El) .nil
            (fun _ _ _ _ => TraceKernel.rmv ad sc g 0 (basis i) b) b)
        (TraceKernel.mergeE ad (TraceKernel.forceE (TraceKernel.hasA 13 b) fun b =>
          El.rec (motive := fun _ => El) .nil (fun _ _ _ _ => TraceKernel.rgam ad sc g (1 - q)
            (El.rec (motive := fun _ => El) .nil (fun c p _ ih => .cons (Nat.sub c 8192) p ih) b))
              b) (directA dm g q b)) := rfl
  rw [e, forceE_eq]
  simp only [close, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  exact key

/-- **The inner photon around a state.** -/
theorem sig_rel (h : Arith ad sc dm R T dim) (ha : ElRel R a S) :
    ElRel R (TraceKernel.sig dm a) (around (.single 0 dim) S) := by
  refine lift_rel rfl (fun c p t P hp => .inr ⟨c, _, _, rfl, rfl, ?_⟩) ha
  have h1 := sdim_rel h (n := Nat.land (grade c + 1) 1) (by rw [land_one]; omega)
    (2 * grade c) hp
  have h2 : (-1 : AddMonoidAlgebra A ℕ) ^ Nat.land (grade c + 1) 1 = (-1) ^ (grade c + 1) := by
    rw [land_one, neg_one_pow_mod]
  rw [h2] at h1
  rw [grade_eq]
  exact h1

end QED.FourLoop.TraceModel

end
