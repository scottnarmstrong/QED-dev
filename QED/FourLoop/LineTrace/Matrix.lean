/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Code

/-!
# The matrices of codes, and the operations on them

At given values `β q` of the open indices a code is a matrix, `codeVal`. The matrix of an index is
the slashed vector `ι` times a unit vector, where `ι ^ 2 = -1`; its square is `1`.

* `newT`, `cutT`, `tagT`: a letter more, a letter less, a letter that leaves a tag;
* `vecT`, `openT`, `closeT`, `aroundT`: the operations on one code;
* `val_vecT`: the product with a slashed vector from one of the two sides;
* `val_openT`: the product with the matrix of an index, which is opened;
* `val_closeT`: the product with the matrix of an open index, summed over the index;
* `val_aroundT`: the sum over an index around the matrix.
-/

@[expose] public section

open Finset QED.FourLoop.TraceBlade
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace

/-! ### The operations on one code -/

noncomputable section Ops

variable {C : Type*} [CommRing C]

/-- A new letter `i` from one side. -/
def newT (s : Bool) (i c : ℕ) : State C :=
  if c.testBit i then 0 else .single (c + 2 ^ i) ((-1) ^ pas s c i)

/-- The letter `j` is contracted, with the factor `x`. -/
def cutT (s : Bool) (j : ℕ) (x : C) (c : ℕ) : State C :=
  if c.testBit j then .single (c - 2 ^ j) ((-1) ^ pas s c j * x) else 0

/-- The letter `j` is contracted and leaves the tag `y`. -/
def tagT (s : Bool) (j y c : ℕ) : State C :=
  if c.testBit j then .single (c + y - 2 ^ j) ((-1) ^ pas s c j) else 0

/-- The product with the vector `∑ n * generator i` over the pairs `(i, n)` of the list `v`. The
numbers `x j` are its scalar products with the generators. -/
def vecT (s : Bool) (v : List (ℕ × ℤ)) (x : ℕ → C) (c : ℕ) : State C :=
  (v.map fun e => (e.2 : C) • newT s e.1 c).sum + ∑ j ∈ range 5, cutT s j (x j) c +
    ∑ q ∈ range 6, (v.map fun e =>
      (e.2 : C) • tagT s (5 + q) ((e.1 + 1) * 2 ^ (11 + 4 * q)) c).sum

/-- The product with the matrix of the index `q`, which is opened. -/
def openT (s : Bool) (q c : ℕ) : State C :=
  newT s (5 + q) c + ∑ i ∈ range 5, tagT s i ((i + 1) * 2 ^ (11 + 4 * q)) c +
    ∑ r ∈ range 6, tagT s (5 + r) ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) c

/-- The product with the matrix of the open index `q`, summed over the index. The numbers `x i j`
are the scalar products of the generators. -/
def closeT (dim : C) (x : ℕ → ℕ → C) (s : Bool) (q c : ℕ) : State C :=
  if c.testBit (5 + q) then
    .single (c - 2 ^ (5 + q)) ((-1) ^ pas s c (5 + q) * (dim - (grade c - 1 : ℕ)))
  else if dig q c = 0 then 0
  else if dig q c ≤ 5 then
    vecT s [(dig q c - 1, 1)] (x (dig q c - 1)) (c - dig q c * 2 ^ (11 + 4 * q))
  else openT s (dig q c - 8)
    (c - (dig q c * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * (dig q c - 8))))

/-- The sum over an index around the matrix. -/
def aroundT (dim : C) (c : ℕ) : State C :=
  .single c ((-1) ^ grade c * (dim - (2 * grade c : ℕ)))

end Ops

/-! ### The matrix of a code -/

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] (G : Gammas R A D)
  (ι : R) (P : ℕ → Fin D → R) (β : ℕ → Fin D)

/-- The vector of an index with the value `a`. -/
def unitV (a : Fin D) : Fin D → R := ι • Pi.single a 1

/-- The eleven letters. -/
def letters (j : ℕ) : Fin D → R := if j < 5 then P j else unitV ι (β (j - 5))

/-- The factor of the digit `x` of the index `q`. -/
noncomputable def tagv (q x : ℕ) : R :=
  if x = 0 then 1 else if x ≤ 5 then form R D (P (x - 1)) (unitV ι (β q)) else
    if β q = β (x - 8) then 1 else 0

/-- The product of the factors of six digits. -/
noncomputable def tags (t : ℕ → ℕ) : R := ∏ q ∈ range 6, tagv ι P β q (t q)

variable {ι P β}

/-- For `i < 5` the letter `i` is the vector `P i`. -/
theorem letters_gen {i : ℕ} (hi : i < 5) : letters ι P β i = P i := ite_eq_left hi

/-- The letter `5 + q` is the unit vector of the value of the index `q`. -/
theorem letters_idx (q : ℕ) : letters ι P β (5 + q) = unitV ι (β q) := by
  rw [letters, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A new digit `x` of an index `q` that had the digit `0` multiplies the product of the factors by
the factor of `x`. -/
theorem tags_update {t : ℕ → ℕ} {q : ℕ} (hq : q < 6) (h0 : t q = 0) (x : ℕ) :
    tags ι P β (Function.update t q x) = tags ι P β t * tagv ι P β q x := by
  rw [tags, tags, ← mul_prod_erase _ _ (mem_range.mpr hq),
    ← mul_prod_erase _ (fun q => tagv ι P β q (t q)) (mem_range.mpr hq), Function.update_self,
    h0, tagv, tagv, ite_eq_left rfl, one_mul, mul_comm]
  congr 1
  exact prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)]

/-- The blade depends only on the letters in it. -/
theorem blade_congr {u u' : ℕ → Fin D → R} {b : ℕ}
    (h : ∀ j < 11, b.testBit j = true → u j = u' j) : blade u b = blade u' b := by
  rw [blade, blade]
  congr 1
  exact List.map_congr_left fun j hj => h j (mem_bits.mp hj).1 (mem_bits.mp hj).2

/-- If `ι * ι = -1`, then the form of two unit vectors is `1` for equal values and else `0`. -/
theorem form_unitV (hι : ι * ι = -1) (a b : Fin D) :
    form R D (unitV ι a) (unitV ι b) = if a = b then 1 else 0 := by
  simp only [unitV, map_smul, LinearMap.smul_apply, form_single, Pi.single_apply, smul_eq_mul]
  split_ifs
  · linear_combination -hι
  · ring

/-- A vector from its components. -/
theorem sum_unitV (hι : ι * ι = -1) (v : Fin D → R) :
    ∑ a, form R D v (unitV ι a) • unitV ι a = v := by
  have h (a : Fin D) : form R D v (unitV ι a) • unitV ι a = v a • Pi.single a 1 := by
    rw [form_comm, unitV, map_smul, LinearMap.smul_apply, form_single, smul_smul, smul_eq_mul]
    congr 1
    linear_combination (-v a) * hι
  simp only [h]
  exact (pi_eq_sum_univ' v).symm

/-- The vector of a list of components. -/
def vector (P : ℕ → Fin D → R) (v : List (ℕ × ℤ)) : Fin D → R :=
  (v.map fun e => (e.2 : R) • P e.1).sum

/-- The vector of a list with a first entry is the term of this entry plus the vector of the
rest. -/
theorem vector_cons (P : ℕ → Fin D → R) (e : ℕ × ℤ) (v : List (ℕ × ℤ)) :
    vector P (e :: v) = (e.2 : R) • P e.1 + vector P v := by
  rw [vector, List.map_cons, List.sum_cons, vector]

/-- The embedding of vectors into the exterior algebra is linear. -/
theorem vec_smul_add (c : R) (v w : Fin D → R) : vec (c • v + w) = c • vec v + vec w := by
  rw [vec, map_add, map_smul]

/-- The empty list of components gives the zero vector. -/
theorem vector_nil (P : ℕ → Fin D → R) : vector P [] = 0 := rfl

/-- A sum over eleven letters is the sum over the five generators plus the sum over the six
indices. -/
theorem sum_eleven {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ range 11, f j = ∑ j ∈ range 5, f j + ∑ q ∈ range 6, f (5 + q) := sum_range_add f 5 6

/-- The factor of the digit `i + 1` with `i < 5` is the scalar product of `P i` with the unit vector
of the index. -/
theorem tagv_gen (q : ℕ) {i : ℕ} (hi : i < 5) :
    tagv ι P β q (i + 1) = form R D (P i) (unitV ι (β q)) := by
  rw [tagv, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (by omega : i + 1 ≤ 5),
    Nat.add_sub_cancel]

/-- The factor of the digit `8 + r` is `1` if the indices `q` and `r` have the same value, and else
`0`. -/
theorem tagv_pair (q r : ℕ) : tagv ι P β q (8 + r) = if β q = β r then 1 else 0 := by
  rw [tagv, ite_eq_right (by omega : ¬8 + r = 0), ite_eq_right (by omega : ¬8 + r ≤ 5),
    Nat.add_sub_cancel_left]

/-- The factor of the digit `0` is `1`. -/
theorem tagv_zero (q : ℕ) : tagv ι P β q 0 = 1 := ite_eq_left rfl

variable {O : Finset ℕ} {b : ℕ} {t : ℕ → ℕ}

/-- Adding `x` to the blade adds `x` to the code. -/
theorem enc_add (b x : ℕ) (t : ℕ → ℕ) : enc (b + x) t = enc b t + x := by
  rw [enc, enc, add_right_comm]

/-- Subtracting `x` from a blade that is at least `x` subtracts `x` from the code. -/
theorem enc_sub {b x : ℕ} (h : x ≤ b) (t : ℕ → ℕ) : enc (b - x) t = enc b t - x := by
  rw [enc, enc, ← Nat.sub_add_comm h]

/-- Putting the digit `y` at an index with the digit `0` and subtracting `x` from the blade changes
the code by `y * 2 ^ (11 + 4 * q) - x`. -/
theorem enc_tag {b x y q : ℕ} (hq : q < 6) (h : x ≤ b) (h0 : t q = 0) :
    enc b t + y * 2 ^ (11 + 4 * q) - x = enc (b - x) (Function.update t q y) := by
  rw [enc_update hq h0, enc_sub h, Nat.sub_add_comm (show x ≤ enc b t from h.trans
    (Nat.le_add_right _ _))]

/-- A scalar factor of the first argument of `sideMul` can be taken out. -/
theorem sideMul_smul (s : Bool) (c : R) (x y : A) : sideMul s (c • x) y = c • sideMul s x y := by
  cases s
  · exact smul_mul_assoc c x y
  · exact mul_smul_comm c y x

/-- A scalar factor of the second argument of `sideMul` can be taken out. -/
theorem sideMul_smul' (s : Bool) (c : R) (x y : A) : sideMul s x (c • y) = c • sideMul s x y := by
  cases s
  · exact mul_smul_comm c x y
  · exact smul_mul_assoc c y x

/-- The product from one side is additive in the element that is multiplied to it. -/
theorem sideMul_add {B : Type*} [Ring B] (s : Bool) (x y z : B) :
    sideMul s x (y + z) = sideMul s x y + sideMul s x z := by
  cases s
  · exact mul_add x y z
  · exact add_mul y z x

/-- The product from one side with a sum is the sum of the products. -/
theorem sideMul_sum {B κ : Type*} [Ring B] (s : Bool) (S : Finset κ) (x : B) (f : κ → B) :
    sideMul s x (∑ a ∈ S, f a) = ∑ a ∈ S, sideMul s x (f a) := by
  cases s
  · exact mul_sum S f x
  · exact sum_mul S f x

/-- The product from one side with zero is zero. -/
theorem sideMul_zero {B : Type*} [Ring B] (s : Bool) (x : B) : sideMul s x 0 = 0 := by
  cases s
  · exact mul_zero x
  · exact zero_mul x

variable [Invertible (2 : R)] (ι P β)

/-- The matrix of a blade with six digits. -/
noncomputable def fitVal (b : ℕ) (t : ℕ → ℕ) : A :=
  tags ι P β t • G.blade (blade (letters ι P β) b)

/-- **The matrix of a code.** -/
noncomputable def codeVal (c : ℕ) : A := fitVal G ι P β c fun q => dig q c

/-- **The matrix of a state.** -/
noncomputable def stateVal : State R →ₗ[R] A := Finsupp.linearCombination R (codeVal G ι P β)

/-- The matrix of a state with one code and the coefficient `x` is `x` times the matrix of the
code. -/
theorem stateVal_single (c : ℕ) (x : R) :
    stateVal G ι P β (.single c x) = x • codeVal G ι P β c :=
  Finsupp.linearCombination_single R x c

/-- The matrix of the code of a blade below `2048` and digits below `16` is the matrix of this blade
and these digits. -/
theorem codeVal_enc (hb : b < 2048) (ht : ∀ q < 6, t q < 16) :
    codeVal G ι P β (enc b t) = fitVal G ι P β b t := by
  rw [codeVal, fitVal, fitVal]
  congr 1
  · exact prod_congr rfl fun q hq => by
      simp only [dig_enc hb ht (mem_range.mp hq)]
  · rw [blade, blade, bits_enc hb]

variable {G ι P β}

/-- For a blade with the open indices `O` the matrix of its code is the matrix of the blade and the
digits. -/
theorem Fits.val (h : Fits O b t) :
    codeVal G ι P β (enc b t) = fitVal G ι P β b t := codeVal_enc G ι P β h.lt h.dig_lt

/-! ### The product with a letter -/

/-- The product of a blade with a slashed vector: the antisymmetric product and the
contractions. -/
theorem side_slash (s : Bool) (u : ℕ → Fin D → R) (v : Fin D → R) (b : ℕ) :
    sideMul s (G.blade (blade u b)) (G.slash v) = G.blade (sideMul s (blade u b) (vec v)) +
      ∑ j ∈ range 11, if b.testBit j then
        ((-1) ^ pas s b j * form R D v (u j)) • G.blade (blade u (b - 2 ^ j)) else 0 := by
  rw [side_blade_slash, sideCut_blade s v b (fun j => b - 2 ^ j)
    (fun j _ hj => by rw [testBit_sub hj, ite_eq_left rfl])
    (fun j _ hj k hk => by rw [testBit_sub hj, ite_eq_right hk]), map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_smul, form_apply, pow_succ]
    congr 1
    ring
  · rw [map_zero]

/-- The antisymmetric product with a letter. -/
theorem side_letter (s : Bool) (u : ℕ → Fin D → R) {b i : ℕ} (hi : i < 11) :
    G.blade (sideMul s (blade u b) (vec (u i))) =
      if b.testBit i then 0 else (-1 : R) ^ pas s b i • G.blade (blade u (b + 2 ^ i)) := by
  split_ifs with h
  · rw [side_vec_self s hi h, map_zero]
  · have h := Bool.eq_false_of_not_eq_true h
    rw [side_vec s hi h (c := b + 2 ^ i) (by rw [testBit_add h, ite_eq_left rfl])
      (fun j hj => by rw [testBit_add h, ite_eq_right hj]), map_smul]

/-- The value of a new letter. -/
theorem Fits.val_newT (h : Fits O b t) (s : Bool) {i : ℕ} (hi : i < 11) :
    stateVal G ι P β (newT s i (enc b t)) = tags ι P β t •
      G.blade (sideMul s (blade (letters ι P β) b) (vec (letters ι P β i))) := by
  rw [side_letter s _ hi, newT, testBit_enc h.lt hi]
  split_ifs with h1
  · rw [map_zero, smul_zero]
  · have h1 := Bool.eq_false_of_not_eq_true h1
    rw [stateVal_single, ← enc_add, codeVal_enc G ι P β (add_lt hi h.lt h1) h.dig_lt, fitVal,
      pas_enc h.lt t s hi, smul_comm]

/-- The value of a contraction with a generator. -/
theorem Fits.val_cutT (h : Fits O b t) (s : Bool) {j : ℕ} (hj : j < 5) (v : Fin D → R) :
    stateVal G ι P β (cutT s j (form R D v (P j)) (enc b t)) = tags ι P β t •
      if b.testBit j then ((-1) ^ pas s b j * form R D v (letters ι P β j)) •
        G.blade (blade (letters ι P β) (b - 2 ^ j)) else 0 := by
  have hj' : j < 11 := by omega
  rw [cutT, testBit_enc h.lt hj']
  split_ifs with h1
  · rw [stateVal_single, ← enc_sub (two_pow_le h1), (h.sub_gen hj h1).val, fitVal,
      pas_enc h.lt t s hj', letters_gen hj, smul_comm]
  · rw [map_zero, smul_zero]

/-- The value of a contraction with an index of the blade. -/
theorem Fits.val_tagT (h : Fits O b t) (s : Bool) {q i : ℕ} (hq : q < 6) (hi : i < 5) :
    stateVal G ι P β (tagT s (5 + q) ((i + 1) * 2 ^ (11 + 4 * q)) (enc b t)) = tags ι P β t •
      if b.testBit (5 + q) then ((-1) ^ pas s b (5 + q) *
        form R D (P i) (letters ι P β (5 + q))) •
          G.blade (blade (letters ι P β) (b - 2 ^ (5 + q))) else 0 := by
  have hj' : 5 + q < 11 := by omega
  rw [tagT, testBit_enc h.lt hj']
  split_ifs with h1
  · rw [stateVal_single, enc_tag hq (two_pow_le h1) (h.of_bit hq h1).2, (h.tag hq hi h1).val,
      fitVal, pas_enc h.lt t s hj', tags_update hq (h.of_bit hq h1).2, letters_idx, tagv_gen _ hi,
      smul_smul, smul_smul]
    congr 1
    ring
  · rw [map_zero, smul_zero]

/-- **The product with a slashed vector.** -/
theorem Fits.val_vecT (h : Fits O b t) (s : Bool) {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, e.1 < 5)
    {x : ℕ → R} (hx : ∀ j < 5, x j = form R D (vector P v) (P j)) :
    stateVal G ι P β (vecT s v x (enc b t)) =
      sideMul s (codeVal G ι P β (enc b t)) (G.slash (vector P v)) := by
  have h1 : (v.map fun e => stateVal G ι P β ((e.2 : R) • newT s e.1 (enc b t))).sum =
      tags ι P β t • G.blade (sideMul s (blade (letters ι P β) b) (vec (vector P v))) := by
    clear hx
    induction v with
    | nil => simp only [vector_nil, List.map_nil, List.sum_nil, vec, map_zero,
        sideMul_zero, smul_zero]
    | cons e v ih =>
      have he := hv e List.mem_cons_self
      rw [List.map_cons, List.sum_cons, ih fun e he => hv e (List.mem_cons_of_mem _ he), map_smul,
        h.val_newT s (by omega), letters_gen he, vector_cons, vec_smul_add, sideMul_add,
        sideMul_smul',
        map_add, map_smul, smul_add,
        smul_comm (tags ι P β t)]
  have h3 : ∀ q < 6, (v.map fun e => stateVal G ι P β
      ((e.2 : R) • tagT s (5 + q) ((e.1 + 1) * 2 ^ (11 + 4 * q)) (enc b t))).sum =
      tags ι P β t • if b.testBit (5 + q) then ((-1) ^ pas s b (5 + q) *
        form R D (vector P v) (letters ι P β (5 + q))) •
          G.blade (blade (letters ι P β) (b - 2 ^ (5 + q))) else 0 := by
    intro q hq
    clear h1 hx
    induction v with
    | nil => simp only [vector_nil, List.map_nil, List.sum_nil, map_zero, LinearMap.zero_apply,
        mul_zero, zero_smul, ite_self, smul_zero]
    | cons e v ih =>
      have he := hv e List.mem_cons_self
      rw [List.map_cons, List.sum_cons, ih fun e he => hv e (List.mem_cons_of_mem _ he), map_smul,
        h.val_tagT s hq he, vector_cons, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply]
      split_ifs
      · simp only [smul_smul, ← add_smul, smul_eq_mul]
        congr 1
        ring
      · simp only [smul_zero, add_zero]
  rw [h.val, fitVal, sideMul_smul, side_slash, vecT, map_add, map_add, map_list_sum, map_sum,
    map_sum, List.map_map, sum_eleven, smul_add, smul_add, smul_sum,
    smul_sum, add_assoc]
  refine congrArg₂ (· + ·) h1 (congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_)
    (sum_congr rfl fun q hq => ?_))
  · rw [hx j (mem_range.mp hj), h.val_cutT s (mem_range.mp hj)]
  · rw [map_list_sum, List.map_map]
    exact h3 q (mem_range.mp hq)

/-- **The product with the matrix of an index, which is opened.** -/
theorem Fits.val_openT (hι : ι * ι = -1) (h : Fits O b t) (s : Bool) {q : ℕ} (hq : q < 6)
    (h0 : q ∉ O) : stateVal G ι P β (openT s q (enc b t)) =
      sideMul s (codeVal G ι P β (enc b t)) (G.slash (unitV ι (β q))) := by
  obtain ⟨hb, ht⟩ := h.of_notMem hq h0
  have h2 : ∀ i < 5, stateVal G ι P β (tagT s i ((i + 1) * 2 ^ (11 + 4 * q)) (enc b t)) =
      tags ι P β t • if b.testBit i then ((-1) ^ pas s b i *
        form R D (unitV ι (β q)) (letters ι P β i)) •
          G.blade (blade (letters ι P β) (b - 2 ^ i)) else 0 := by
    intro i hi
    have hi' : i < 11 := by omega
    rw [tagT, testBit_enc h.lt hi']
    split_ifs with h1
    · rw [stateVal_single, enc_tag hq (two_pow_le h1) ht, (h.open_gen hq hi h0 h1).val, fitVal,
        pas_enc h.lt t s hi', tags_update hq ht, letters_gen hi, tagv_gen _ hi,
        smul_smul, smul_smul, form_comm]
      congr 1
      ring
    · rw [map_zero, smul_zero]
  have h3 : ∀ r < 6, stateVal G ι P β (tagT s (5 + r)
      ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) (enc b t)) =
      tags ι P β t • if b.testBit (5 + r) then ((-1) ^ pas s b (5 + r) *
        form R D (unitV ι (β q)) (letters ι P β (5 + r))) •
          G.blade (blade (letters ι P β) (b - 2 ^ (5 + r))) else 0 := by
    intro r hr
    have hr' : 5 + r < 11 := by omega
    rw [tagT, testBit_enc h.lt hr']
    split_ifs with h1
    · have hrq : r ≠ q := fun e => by rw [e, hb] at h1; exact Bool.false_ne_true h1
      have h4 := (h.of_bit hr h1).2
      have h5 : Function.update t q (8 + r) r = 0 := by rw [Function.update_of_ne hrq, h4]
      rw [stateVal_single, ← add_assoc, ← enc_update hq ht, enc_tag hr (two_pow_le h1) h5,
        (h.open_pair hq hr h0 h1).val, fitVal, pas_enc h.lt t s hr', tags_update hr h5,
        tags_update hq ht, letters_idx, form_unitV hι, tagv_pair, tagv_pair, smul_smul, smul_smul]
      congr 1
      by_cases e : β q = β r
      · rw [ite_eq_left e, ite_eq_left e.symm]
        ring
      · rw [ite_eq_right e, ite_eq_right fun e' => e e'.symm]
        ring
    · rw [map_zero, smul_zero]
  rw [h.val, fitVal, sideMul_smul, side_slash, openT, map_add, map_add, map_sum, map_sum,
    sum_eleven, smul_add, smul_add, smul_sum, smul_sum, add_assoc,
    h.val_newT s (by omega), letters_idx]
  congr 2
  · exact sum_congr rfl fun i hi => h2 i (mem_range.mp hi)
  · exact sum_congr rfl fun r hr => h3 r (mem_range.mp hr)

/-! ### The sum over an open index -/

omit [Invertible (2 : R)] in
/-- An index that is not open does not matter for the tags. -/
theorem Fits.tags_indep (h : Fits O b t) {q : ℕ} (h0 : q ∉ O) (a : Fin D) :
    tags ι P (Function.update β q a) t = tags ι P β t := by
  refine prod_congr rfl fun r hr => ?_
  have hr := mem_range.mp hr
  by_cases hrO : r ∈ O
  · have hrq : r ≠ q := fun e => h0 (e ▸ hrO)
    rcases h.cases hr hrO with ⟨_, h1⟩ | ⟨_, ⟨i, hi, h1⟩ | ⟨p, hp, _, hpO, h1, _⟩⟩
    · rw [h1, tagv_zero, tagv_zero]
    · rw [h1, tagv_gen _ hi, tagv_gen _ hi, Function.update_of_ne hrq]
    · have hpq : p ≠ q := fun e => h0 (e ▸ hpO)
      rw [h1, tagv_pair, tagv_pair, Function.update_of_ne hrq, Function.update_of_ne hpq]
  · rw [(h.of_notMem hr hrO).2, tagv_zero, tagv_zero]

omit [Invertible (2 : R)] in
/-- An index that is not open does not matter for the blade. -/
theorem Fits.blade_indep (h : Fits O b t) {q : ℕ} (hq : q < 6) (h0 : q ∉ O) (a : Fin D) :
    blade (letters ι P (Function.update β q a)) b = blade (letters ι P β) b := by
  refine blade_congr fun j hj hbj => ?_
  rw [letters, letters]
  split_ifs with h5
  · rfl
  · have : j - 5 ≠ q := fun e => by
      rw [show j = 5 + q by omega, (h.of_notMem hq h0).1] at hbj
      exact Bool.false_ne_true hbj
    rw [Function.update_of_ne this]

/-- An index that is not open does not matter. -/
theorem Fits.val_indep (h : Fits O b t) {q : ℕ} (hq : q < 6) (h0 : q ∉ O) (a : Fin D) :
    fitVal G ι P (Function.update β q a) b t = fitVal G ι P β b t := by
  rw [fitVal, fitVal, h.tags_indep h0, h.blade_indep hq h0]

/-- The sum of an open index that is a factor of the blade with the matrix from the same side. -/
theorem sum_side (hι : ι * ι = -1) (s : Bool) (l : List (Fin D → R)) :
    ∑ a, sideMul s (G.blade (sideMul s (wedge l) (vec (unitV ι a)))) (G.slash (unitV ι a)) =
      ((D : R) - l.length) • G.blade (wedge l) := by
  have key : ∑ a, sideMul s (G.blade (sideMul s (wedge l) (vec (Pi.single a (1 : R))))) (G.g a) =
      (-((D : R) - l.length)) • G.blade (wedge l) := by
    cases s
    · exact G.sum_open l
    · have h (a : Fin D) : G.g a * G.blade (vec (Pi.single a 1) * wedge l) = -G.blade (wedge l) -
          G.blade (vec (Pi.single a 1) * cut (Pi.single a 1) (wedge l)) := by
        rw [← G.slash_single, G.slash_mul_blade, vec_vec, map_zero, zero_add, cut_vec_mul,
          form_single, Pi.single_eq_same, neg_smul, one_smul, map_sub, map_neg]
      change ∑ a, G.g a * G.blade (vec (Pi.single a 1) * wedge l) = _
      simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← map_sum]
      have h2 := congrArg G.blade (euler_wedge l)
      rw [euler, map_neg, map_smul] at h2
      rw [sub_eq_add_neg, h2, ← Nat.cast_smul_eq_nsmul R]
      module
  have h (a : Fin D) : sideMul s (G.blade (sideMul s (wedge l) (vec (unitV ι a))))
      (G.slash (unitV ι a)) =
      (ι * ι) • sideMul s (G.blade (sideMul s (wedge l) (vec (Pi.single a (1 : R))))) (G.g a) := by
    rw [unitV, map_smul, G.slash_single, sideMul_smul', vec, map_smul, sideMul_smul', map_smul,
      sideMul_smul, smul_smul]
  simp only [h]
  rw [← smul_sum, key, hι, smul_smul, neg_one_mul, neg_neg]

/-- **The product with the matrix of an open index, summed over the index.** -/
theorem Fits.val_closeT (hι : ι * ι = -1) (h : Fits O b t) (s : Bool) {q : ℕ} (hq : q < 6)
    (h0 : q ∈ O) : stateVal G ι P β (closeT (D : R) (fun i j => form R D (P i) (P j)) s q
      (enc b t)) = ∑ a, sideMul s (codeVal G ι P (Function.update β q a) (enc b t))
        (G.slash (unitV ι a)) := by
  have hqb : 5 + q < 11 := by omega
  rw [closeT, testBit_enc h.lt hqb, dig_enc h.lt h.dig_lt hq]
  rcases h.cases hq h0 with ⟨h1, h2⟩ | ⟨h1, ⟨i, hi, h2⟩ | ⟨r, hr, hrq, hrO, h2, h3⟩⟩
  · -- a factor of the blade
    have h4 := h.close_bit hq h1
    have h5 (a : Fin D) : codeVal G ι P (Function.update β q a) (enc b t) =
        (tags ι P β t * (-1) ^ pas s b (5 + q)) • G.blade (sideMul s
          (blade (letters ι P β) (b - 2 ^ (5 + q))) (vec (unitV ι a))) := by
      have h7 := h4.tags_indep (ι := ι) (P := P) (β := β) (notMem_erase q O) a
      have h8 := h4.blade_indep (ι := ι) (P := P) (β := β) hq (notMem_erase q O) a
      rw [h.val, fitVal, h7, blade_eq_side s hqb h1 (c := b - 2 ^ (5 + q))
        (by rw [testBit_sub h1, ite_eq_left rfl])
        (fun j hj => by rw [testBit_sub h1, ite_eq_right hj]), map_smul, smul_smul, h8,
        letters_idx, Function.update_self]
    simp only [h5, sideMul_smul]
    rw [ite_eq_left h1, stateVal_single, ← enc_sub (two_pow_le h1), h4.val, fitVal, ← smul_sum,
      blade, sum_side hι, List.length_map, pas_enc h.lt t s hqb, grade_enc h.lt, ← grade_sub hqb h1,
      Nat.add_sub_cancel, smul_smul, smul_smul, grade]
    congr 1
    ring
  · -- the component of a generator
    have h4 := h.close_gen hq hi h2
    have h5 : enc b t = enc b (Function.update t q 0) + (i + 1) * 2 ^ (11 + 4 * q) := by
      rw [← enc_update hq (Function.update_self q 0 t), Function.update_idem, ← h2,
        Function.update_eq_self]
    have h6 (a : Fin D) : codeVal G ι P (Function.update β q a) (enc b t) =
        form R D (P i) (unitV ι a) • codeVal G ι P β (enc b (Function.update t q 0)) := by
      have h7 := tags_update (ι := ι) (P := P) (β := Function.update β q a) hq
        (Function.update_self q 0 t) (i + 1)
      rw [Function.update_idem, ← h2, Function.update_eq_self, h2, tagv_gen _ hi,
        Function.update_self] at h7
      rw [h.val, h4.val, ← h4.val_indep hq (notMem_erase q O) a, fitVal, fitVal, h7, smul_smul,
        mul_comm]
    simp only [h6, sideMul_smul, ← sideMul_smul', ← map_smul]
    rw [← sideMul_sum, ← map_sum, sum_unitV hι, h1, ite_eq_right Bool.false_ne_true, h2,
      ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (by omega : i + 1 ≤ 5), Nat.add_sub_cancel, h5,
      Nat.add_sub_cancel]
    have h8 : vector P [(i, 1)] = P i := by
      rw [vector, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one,
        one_smul]
    rw [h4.val_vecT s (by simpa using hi) (fun j _ => by rw [h8]), h8]
  · -- a pair
    have h4 := h.close_pair hq hr h2
    have hrq' : Function.update t q 0 r = 8 + q := by rw [Function.update_of_ne hrq, h3]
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
    have hq' : q ∉ (O.erase q).erase r := fun e => notMem_erase q O (mem_of_mem_erase e)
    have h6 (a : Fin D) : codeVal G ι P (Function.update β q a) (enc b t) =
        (if a = β r then (1 : R) else 0) •
          codeVal G ι P β (enc b (Function.update (Function.update t q 0) r 0)) := by
      have h7 : tags ι P (Function.update β q a) t = tags ι P (Function.update β q a)
          (Function.update (Function.update t q 0) r 0) * (if a = β r then (1 : R) else 0) := by
        conv_lhs => rw [h10]
        rw [tags_update hr h11, tags_update hq h9, tagv_pair, tagv_pair, Function.update_self,
          Function.update_of_ne hrq, mul_assoc]
        congr 1
        by_cases e : a = β r
        · rw [ite_eq_left e, ite_eq_left e.symm, one_mul]
        · rw [ite_eq_right e, ite_eq_right fun e' => e e'.symm, zero_mul]
      rw [h.val, h4.val, ← h4.val_indep hq hq' a, fitVal, fitVal, h7, smul_smul, mul_comm]
    simp only [h6, sideMul_smul]
    simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
    rw [h1, ite_eq_right Bool.false_ne_true, h2, ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel_left, h5, Nat.add_sub_cancel,
      h4.val_openT hι s hr (notMem_erase r _)]

/-- **The sum over an index around the matrix.** -/
theorem val_aroundT (hι : ι * ι = -1) (c : ℕ) : stateVal G ι P β (aroundT (D : R) c) =
    ∑ a, G.slash (unitV ι a) * codeVal G ι P β c * G.slash (unitV ι a) := by
  have h (a : Fin D) : G.slash (unitV ι a) * codeVal G ι P β c * G.slash (unitV ι a) =
      (tags ι P β (fun q => dig q c) * (ι * ι)) •
        (G.g a * G.blade (blade (letters ι P β) c) * G.g a) := by
    rw [unitV, map_smul, G.slash_single, codeVal, fitVal]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  simp only [h]
  rw [← smul_sum, blade, G.sum_blade, aroundT, stateVal_single, codeVal, fitVal, blade, hι,
    List.length_map, smul_smul, smul_smul, grade]
  congr 1
  push_cast
  ring

end QED.FourLoop.LineTrace

end
