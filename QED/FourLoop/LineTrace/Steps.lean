/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Near
public import QED.FourLoop.LineTrace.Rename

/-!
# The operations on states

The operations on one code extend to states, that is to combinations of codes. For the states in
which exactly the indices of a set are open, each of them is an operation on the matrices.

* `lift`: the linear extension; `Fin`: the states in which the indices of a set are open;
* `val_vec`, `val_open`, `val_close`, `val_around`, `val_move`: the matrices of the results;
* `fin_vec`, `fin_open`, `fin_close`, `fin_around`, `fin_move`, `fin_cut`: the open indices.
-/

@[expose] public section

open Finset QED.FourLoop.TraceBlade QED.FourLoop.TraceBlade.Code
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace

section States

variable {C : Type*} [CommRing C]

/-- The linear map with the values `T c` on the codes. -/
noncomputable def lift (T : ℕ → State C) : State C →ₗ[C] State C := Finsupp.linearCombination C T

/-- The linear extension of `T` sends a state with one code and the coefficient `x` to `x` times the
value of `T` at this code. -/
theorem lift_single (T : ℕ → State C) (c : ℕ) (x : C) : lift T (.single c x) = x • T c :=
  Finsupp.linearCombination_single C x c

variable (C) in
/-- The states in which exactly the indices of the set `O` are open. -/
noncomputable def Open (O : Finset ℕ) : Submodule C (State C) :=
  Finsupp.supported C C {c | Good O c}

variable {O : Finset ℕ} {S : State C}

/-- A state with one code whose open indices are those of `O` belongs to the states with these open
indices. -/
theorem single_mem {c : ℕ} (h : Good O c) (x : C) : Finsupp.single c x ∈ Open C O :=
  Finsupp.single_mem_supported C x h

/-- Linear maps that agree on the codes agree on the states. -/
theorem eq_of_codes {N : Type*} [AddCommGroup N] [Module C N] {f g : State C →ₗ[C] N}
    (hS : S ∈ Open C O) (h : ∀ c, Good O c → f (.single c 1) = g (.single c 1)) : f S = g S := by
  rw [Open, Finsupp.supported_eq_span_single] at hS
  refine LinearMap.eqOn_span (f := f) (g := g) ?_ hS
  rintro _ ⟨c, hc, rfl⟩
  exact h c hc

/-- If `T` sends every code with the open indices `O` into the states with the open indices `O'`,
then its linear extension sends the states of `O` there. -/
theorem lift_mem {O' : Finset ℕ} {T : ℕ → State C} (hS : S ∈ Open C O)
    (h : ∀ c, Good O c → T c ∈ Open C O') : lift T S ∈ Open C O' := by
  rw [Open, Finsupp.supported_eq_span_single] at hS
  refine Submodule.span_induction (p := fun S _ => lift T S ∈ Open C O') ?_ ?_ ?_ ?_ hS
  · rintro _ ⟨c, hc, rfl⟩
    rw [lift_single, one_smul]
    exact h c hc
  · rw [map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-! ### The open indices -/

variable {b : ℕ} {t : ℕ → ℕ}

/-- The code of a blade with the open indices `O` has exactly these open indices. -/
theorem Fits.good (h : Fits O b t) : Good O (enc b t) := ⟨b, t, h, rfl⟩

/-- A new generator keeps the open indices. -/
theorem Fits.new_mem (h : Fits O b t) (s : Bool) {i : ℕ} (hi : i < 5) :
    (newT s i (enc b t) : State C) ∈ Open C O := by
  rw [newT, testBit_enc h.lt (by omega)]
  split_ifs with h1
  · exact zero_mem _
  · rw [← enc_add]
    exact single_mem (h.add_gen hi (Bool.eq_false_of_not_eq_true h1)).good _

/-- A contraction with a generator keeps the open indices. -/
theorem Fits.cut_mem (h : Fits O b t) (s : Bool) {j : ℕ} (hj : j < 5) (x : C) :
    cutT s j x (enc b t) ∈ Open C O := by
  rw [cutT, testBit_enc h.lt (by omega)]
  split_ifs with h1
  · rw [← enc_sub (two_pow_le h1)]
    exact single_mem (h.sub_gen hj h1).good _
  · exact zero_mem _

/-- A contraction that leaves the tag of a generator at an index of the blade keeps the open
indices. -/
theorem Fits.tag_mem (h : Fits O b t) (s : Bool) {q i : ℕ} (hq : q < 6) (hi : i < 5) :
    (tagT s (5 + q) ((i + 1) * 2 ^ (11 + 4 * q)) (enc b t) : State C) ∈ Open C O := by
  rw [tagT, testBit_enc h.lt (by omega)]
  split_ifs with h1
  · rw [enc_tag hq (two_pow_le h1) (h.of_bit hq h1).2]
    exact single_mem (h.tag hq hi h1).good _
  · exact zero_mem _

/-- The product with a vector keeps the open indices. -/
theorem Fits.vec_mem (h : Fits O b t) (s : Bool) {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, e.1 < 5)
    (x : ℕ → C) : vecT s v x (enc b t) ∈ Open C O := by
  refine add_mem (add_mem (list_sum_mem fun y hy => ?_)
    (sum_mem fun j hj => h.cut_mem s (mem_range.mp hj) _))
    (sum_mem fun q hq => list_sum_mem fun y hy => ?_)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact Submodule.smul_mem _ _ (h.new_mem s (hv e he))
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact Submodule.smul_mem _ _ (h.tag_mem s (mem_range.mp hq) (hv e he))

/-- The product with the matrix of a new index adds this index to the open indices. -/
theorem Fits.open_mem (h : Fits O b t) (s : Bool) {q : ℕ} (hq : q < 6) (h0 : q ∉ O) :
    (openT s q (enc b t) : State C) ∈ Open C (insert q O) := by
  obtain ⟨hb, ht⟩ := h.of_notMem hq h0
  refine add_mem (add_mem ?_ (sum_mem fun i hi => ?_)) (sum_mem fun r hr => ?_)
  · rw [newT, testBit_enc h.lt (by omega), hb, ite_eq_right Bool.false_ne_true, ← enc_add]
    exact single_mem (h.open_bit hq h0).good _
  · have hi := mem_range.mp hi
    rw [tagT, testBit_enc h.lt (by omega)]
    split_ifs with h1
    · rw [enc_tag hq (two_pow_le h1) ht]
      exact single_mem (h.open_gen hq hi h0 h1).good _
    · exact zero_mem _
  · have hr := mem_range.mp hr
    rw [tagT, testBit_enc h.lt (by omega)]
    split_ifs with h1
    · have hrq : r ≠ q := fun e => by rw [e, hb] at h1; exact Bool.false_ne_true h1
      have h5 : Function.update t q (8 + r) r = 0 := by
        rw [Function.update_of_ne hrq, (h.of_bit hr h1).2]
      rw [← add_assoc, ← enc_update hq ht, enc_tag hr (two_pow_le h1) h5]
      exact single_mem (h.open_pair hq hr h0 h1).good _
    · exact zero_mem _

/-- The product with the matrix of an open index, summed over the index, removes this index from the
open indices. -/
theorem Fits.close_mem (h : Fits O b t) (dim : C) (x : ℕ → ℕ → C) (s : Bool) {q : ℕ} (hq : q < 6)
    (h0 : q ∈ O) : closeT dim x s q (enc b t) ∈ Open C (O.erase q) := by
  rw [closeT, testBit_enc h.lt (by omega), dig_enc h.lt h.dig_lt hq]
  rcases h.cases hq h0 with ⟨h1, h2⟩ | ⟨h1, ⟨i, hi, h2⟩ | ⟨r, hr, hrq, hrO, h2, h3⟩⟩
  · rw [ite_eq_left h1, ← enc_sub (two_pow_le h1)]
    exact single_mem (h.close_bit hq h1).good _
  · have h5 : enc b t = enc b (Function.update t q 0) + (i + 1) * 2 ^ (11 + 4 * q) := by
      rw [← enc_update hq (Function.update_self q 0 t), Function.update_idem, ← h2,
        Function.update_eq_self]
    rw [h1, ite_eq_right Bool.false_ne_true, h2, ite_eq_right (Nat.succ_ne_zero i),
      ite_eq_left (by omega : i + 1 ≤ 5), Nat.add_sub_cancel, h5, Nat.add_sub_cancel]
    exact (h.close_gen hq hi h2).vec_mem s (by simpa using hi) _
  · have h4 := h.close_pair hq hr h2
    have h9 : Function.update (Function.update t q 0) r 0 q = 0 := by
      rw [Function.update_of_ne hrq.symm, Function.update_self]
    have h10 : t = Function.update (Function.update (Function.update (Function.update t q 0) r 0) q
        (8 + r)) r (8 + q) := by
      funext p
      by_cases e1 : p = r
      · rw [e1, Function.update_self, h3]
      · by_cases e2 : p = q
        · rw [e2, Function.update_of_ne hrq.symm, Function.update_self, h2]
        · simp only [Function.update_of_ne e1, Function.update_of_ne e2]
    have h11 : Function.update (Function.update (Function.update t q 0) r 0) q (8 + r) r = 0 := by
      rw [Function.update_of_ne hrq, Function.update_self]
    have h5 : enc b t = enc b (Function.update (Function.update t q 0) r 0) +
        ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) := by
      conv_lhs => rw [h10]
      rw [enc_update hr h11, enc_update hq h9, add_assoc]
    rw [h1, ite_eq_right Bool.false_ne_true, h2, ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel_left, h5, Nat.add_sub_cancel]
    have h6 := h4.open_mem (C := C) s hr (notMem_erase r _)
    rwa [insert_erase (mem_erase.mpr ⟨hrq, hrO⟩)] at h6

/-! ### The states -/

/-- The product with a vector maps states with the open indices `O` to states with the same open
indices. -/
theorem fin_vec (hS : S ∈ Open C O) (s : Bool) {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, e.1 < 5)
    (x : ℕ → C) : lift (vecT s v x) S ∈ Open C O :=
  lift_mem hS fun _ ⟨_, _, h, e⟩ => e ▸ h.vec_mem s hv x

/-- The product with the matrix of a new index maps states with the open indices `O` to states with
this index in addition. -/
theorem fin_open (hS : S ∈ Open C O) (s : Bool) {q : ℕ} (hq : q < 6) (h0 : q ∉ O) :
    lift (openT s q) S ∈ Open C (insert q O) :=
  lift_mem hS fun _ ⟨_, _, h, e⟩ => e ▸ h.open_mem s hq h0

/-- The product with an open index, summed, maps states with the open indices `O` to states without
this index. -/
theorem fin_close (hS : S ∈ Open C O) (dim : C) (x : ℕ → ℕ → C) (s : Bool) {q : ℕ} (hq : q < 6)
    (h0 : q ∈ O) : lift (closeT dim x s q) S ∈ Open C (O.erase q) :=
  lift_mem hS fun _ ⟨_, _, h, e⟩ => e ▸ h.close_mem dim x s hq h0

/-- The sum over an index around the matrix keeps the open indices of a state. -/
theorem fin_around (hS : S ∈ Open C O) (dim : C) : lift (aroundT dim) S ∈ Open C O :=
  lift_mem hS fun _ h => single_mem h _

/-- Renaming the open index `p` to `q` maps states with the open indices `O` to states in which `q`
stands in the place of `p`. -/
theorem fin_move (hS : S ∈ Open C O) {p q : ℕ} (hpq : Names p q) (hp : p ∈ O) (hq : q ∉ O) :
    lift (moveT p q) S ∈ Open C (insert q (O.erase p)) :=
  lift_mem hS fun _ ⟨_, _, h, e⟩ => e ▸ single_mem (h.good_move hpq hp hq) _

/-- The restriction to blades with at most `g` factors is the linear extension of the restriction on
the codes. -/
theorem cutS_eq (g : ℕ) :
    (cutS g : State C →ₗ[C] State C) = lift fun c => if grade c ≤ g then .single c 1 else 0 := rfl

/-- The restriction to blades with at most `g` factors keeps the open indices. -/
theorem fin_cut (hS : S ∈ Open C O) (g : ℕ) : cutS g S ∈ Open C O := by
  rw [cutS_eq]
  refine lift_mem hS fun c h => ?_
  split_ifs
  · exact single_mem h _
  · exact zero_mem _

/-- A blade has at most eleven factors. -/
theorem grade_le (c : ℕ) : grade c ≤ 11 :=
  (List.length_filter_le _ _).trans_eq List.length_range

/-- Eleven letters are all letters. -/
theorem cutS_of_le {g : ℕ} (hg : 11 ≤ g) (S : State C) : cutS g S = S := by
  have h : (cutS g : State C →ₗ[C] State C) = LinearMap.id := by
    refine Finsupp.lhom_ext fun c x => ?_
    rw [cutS_eq, lift_single, ite_eq_left ((grade_le c).trans hg), Finsupp.smul_single, smul_eq_mul,
      mul_one, LinearMap.id_apply]
  rw [h, LinearMap.id_apply]

end States

/-! ### The matrices -/

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] {G : Gammas R A D}
  {ι : R} {P : ℕ → Fin D → R} {β : ℕ → Fin D} {O : Finset ℕ} {S : State R}

/-- The product from one side as a linear map. -/
def sideL (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A] (s : Bool) (y : A) :
    A →ₗ[R] A := if s then LinearMap.mulLeft R y else LinearMap.mulRight R y

/-- The linear map of the product from one side is this product. -/
theorem sideL_apply (s : Bool) (x y : A) : sideL R s y x = sideMul s x y := by cases s <;> rfl

variable [Invertible (2 : R)]

/-- The matrix of the product of a state with a vector is the product of the matrix of the state
with the slashed vector from the same side. -/
theorem val_vec (hS : S ∈ Open R O) (s : Bool) {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, e.1 < 5)
    {x : ℕ → R} (hx : ∀ j < 5, x j = form R D (vector P v) (P j)) :
    stateVal G ι P β (lift (vecT s v x) S) =
      sideMul s (stateVal G ι P β S) (G.slash (vector P v)) := by
  rw [← sideL_apply (R := R)]
  refine eq_of_codes (f := stateVal G ι P β ∘ₗ lift (vecT s v x))
    (g := sideL R s (G.slash (vector P v)) ∘ₗ stateVal G ι P β) hS ?_
  rintro _ ⟨b, t, h, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lift_single, one_smul, stateVal_single, one_smul,
    sideL_apply, h.val_vecT s hv hx]

/-- The matrix of the product with a new index is the product of the matrix of the state with the
matrix of this index from the same side. -/
theorem val_open (hι : ι * ι = -1) (hS : S ∈ Open R O) (s : Bool) {q : ℕ} (hq : q < 6)
    (h0 : q ∉ O) : stateVal G ι P β (lift (openT s q) S) =
      sideMul s (stateVal G ι P β S) (G.slash (unitV ι (β q))) := by
  rw [← sideL_apply (R := R)]
  refine eq_of_codes (f := stateVal G ι P β ∘ₗ lift (openT s q))
    (g := sideL R s (G.slash (unitV ι (β q))) ∘ₗ stateVal G ι P β) hS ?_
  rintro _ ⟨b, t, h, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lift_single, one_smul, stateVal_single, one_smul,
    sideL_apply, h.val_openT hι s hq h0]

/-- The matrix of the product with an open index, summed, is the sum over the values of the index of
the products with its matrix. -/
theorem val_close (hι : ι * ι = -1) (hS : S ∈ Open R O) {x : ℕ → ℕ → R}
    (hx : x = fun i j => form R D (P i) (P j)) (s : Bool) {q : ℕ} (hq : q < 6) (h0 : q ∈ O) :
    stateVal G ι P β (lift (closeT (D : R) x s q) S) =
      ∑ a, sideMul s (stateVal G ι P (Function.update β q a) S) (G.slash (unitV ι a)) := by
  subst hx
  have h1 : ∑ a, sideMul s (stateVal G ι P (Function.update β q a) S) (G.slash (unitV ι a)) =
      (∑ a, sideL R s (G.slash (unitV ι a)) ∘ₗ stateVal G ι P (Function.update β q a)) S := by
    rw [LinearMap.sum_apply]
    exact sum_congr rfl fun a _ => by rw [LinearMap.comp_apply, sideL_apply]
  rw [h1]
  refine eq_of_codes (f := stateVal G ι P β ∘ₗ
    lift (closeT (D : R) (fun i j => form R D (P i) (P j)) s q)) hS ?_
  rintro _ ⟨b, t, h, rfl⟩
  rw [LinearMap.comp_apply, lift_single, one_smul, h.val_closeT hι s hq h0, LinearMap.sum_apply]
  exact sum_congr rfl fun a _ => by
    rw [LinearMap.comp_apply, sideL_apply, stateVal_single, one_smul]

/-- The matrix of the sum around a state is the sum over all directions of the matrix of the state
between two matrices of the direction. -/
theorem val_around (hι : ι * ι = -1) (S : State R) :
    stateVal G ι P β (lift (aroundT (D : R)) S) =
      ∑ a, G.slash (unitV ι a) * stateVal G ι P β S * G.slash (unitV ι a) := by
  induction S using Finsupp.induction_linear with
  | zero => simp only [map_zero, mul_zero, zero_mul, sum_const_zero]
  | add S T hS hT => simp only [map_add, hS, hT, mul_add, add_mul, sum_add_distrib]
  | single c x =>
    rw [lift_single, map_smul, val_aroundT hι, stateVal_single, smul_sum]
    exact sum_congr rfl fun a _ => by rw [mul_smul_comm, smul_mul_assoc]

/-- The matrix of a state after renaming the index `p` to `q` is its old matrix at the value of `q`
for `p`. -/
theorem val_move (hS : S ∈ Open R O) {p q : ℕ} (hpq : Names p q) (hp : p ∈ O) (hq : q ∉ O) :
    stateVal G ι P β (lift (moveT p q) S) = stateVal G ι P (Function.update β p (β q)) S := by
  refine eq_of_codes (f := stateVal G ι P β ∘ₗ lift (moveT p q))
    (g := stateVal G ι P (Function.update β p (β q))) hS ?_
  rintro _ ⟨b, t, h, rfl⟩
  rw [LinearMap.comp_apply, lift_single, one_smul, h.val_moveT hpq hp hq, stateVal_single, one_smul]

end QED.FourLoop.LineTrace

end
