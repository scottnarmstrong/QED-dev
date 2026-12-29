/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Trace
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Data.Finsupp.Order

/-!
# The ring of the dimension and of the labels

The scalar products of the momenta are linear in the labels, and the program divides by some of
the labels. So its result is a Laurent polynomial with integer coefficients in the variable `0`,
which is the dimension, and in the labels, which are the variables `1, 2, …`.

* `Lab`, `mono`, `ev`: the ring, its monomials, and its values at units of another ring;
* `Gram`, `dataOf`: the scalar products from a table of linear forms, at units of a ring;
* `ev_result`: the result of a program at units is the value of the general result;
* `size`, `Ok`, `Bd`: the sum of the absolute values of the coefficients, a condition on the
  exponents, and both together, with their rules for sums and products.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.LineTrace

noncomputable section

/-! ### The ring -/

/-- The exponents of the dimension, which is the variable `0`, and of the labels. -/
abbrev Exps := ℕ →₀ ℤ

/-- Laurent polynomials in the dimension and the labels. -/
abbrev Lab := AddMonoidAlgebra ℤ Exps

/-- The exponents `m` as a unit of another ring. -/
def monoAdd {R : Type*} [CommRing R] (u : ℕ → Rˣ) : Exps →+ Additive Rˣ :=
  Finsupp.liftAddHom fun i => zmultiplesHom (Additive Rˣ) (Additive.ofMul (u i))

/-- The value of a monomial. -/
def mono {R : Type*} [CommRing R] (u : ℕ → Rˣ) (m : Exps) : Rˣ := (monoAdd u m).toMul

variable {R : Type*} [CommRing R] (u : ℕ → Rˣ)

/-- The value of the monomial without variables is `1`. -/
theorem mono_zero : mono u 0 = 1 := by rw [mono, map_zero]; rfl

/-- The value of a product of monomials is the product of the values. -/
theorem mono_add (m m' : Exps) : mono u (m + m') = mono u m * mono u m' := by
  rw [mono, map_add]; rfl

/-- The value of the monomial of one variable with the exponent `e` is the `e`-th power of its
unit. -/
theorem mono_single (i : ℕ) (e : ℤ) : mono u (.single i e) = u i ^ e := by
  rw [mono, monoAdd, Finsupp.liftAddHom_apply_single]
  rfl

/-- The value of a Laurent polynomial. -/
def ev : Lab →+* R := AddMonoidAlgebra.liftNCRingHom (Int.castRingHom R)
  { toFun := fun m => (mono u m.toAdd : R)
    map_one' := by rw [toAdd_one, mono_zero, Units.val_one]
    map_mul' := fun m m' => by rw [toAdd_mul, mono_add, Units.val_mul] }
  fun _ _ => Commute.all _ _

/-- The value of a Laurent monomial with the coefficient `c` is `c` times the value of the
monomial. -/
theorem ev_single (m : Exps) (c : ℤ) : ev u (.single m c) = c * mono u m :=
  AddMonoidAlgebra.liftNCRingHom_single ..

/-- A variable. -/
def X (i : ℕ) : Labˣ where
  val := .single (.single i 1) 1
  inv := .single (.single i (-1)) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, add_neg_cancel,
      Finsupp.single_zero, one_mul]
    rfl
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, neg_add_cancel,
      Finsupp.single_zero, one_mul]
    rfl

/-- The value of the variable `i` is the unit `u i`. -/
theorem ev_X (i : ℕ) : ev u (X i) = u i := by
  rw [X, ev_single, mono_single, zpow_one, Int.cast_one, one_mul]

/-- The value of the inverse of the variable `i` is the inverse of the unit `u i`. -/
theorem ev_X_inv (i : ℕ) : ev u ((X i)⁻¹ : Labˣ) = ((u i)⁻¹ : Rˣ) := by
  change ev u (.single (.single i (-1)) 1) = _
  rw [ev_single, mono_single, zpow_neg_one, Int.cast_one, one_mul]

/-! ### Data from tables -/

/-- Scalar products as linear forms: the variable `0` stands for the constant `1`. -/
abbrev Gram := ℕ → ℕ → List (ℕ × ℤ)

/-- The value of a linear form. -/
def linOf (l : List (ℕ × ℤ)) : R :=
  (l.map fun e => (e.2 : R) * if e.1 = 0 then (1 : R) else (u e.1 : R)).sum

/-- The data at units of a ring: the dimension, the scalar products, the inverse labels. -/
def dataOf (G : Gram) : Data R := ⟨u 0, fun i j => linOf u (G i j), fun j => ((u (j + 1))⁻¹ : Rˣ)⟩

/-- The value of a linear form in the variables is the linear form in their values. -/
theorem ev_linOf (l : List (ℕ × ℤ)) : ev u (linOf X l) = linOf u l := by
  rw [linOf, linOf, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply, map_mul, map_intCast]
  split_ifs
  · rw [map_one]
  · rw [ev_X]

/-- The image of the data of a table under the value map is the data of the same table at the units
`u`. -/
theorem dataOf_map (G : Gram) : (dataOf X G).map (ev u) = dataOf u G := by
  rw [Data.map, dataOf, dataOf]
  congr 1
  · exact ev_X u 0
  · funext i j
    exact ev_linOf u _
  · funext j
    exact ev_X_inv u _

/-- **The value of the general result.** -/
theorem ev_result (G : Gram) (l : List Ins) : ev u (result (dataOf X G) l) =
    result (dataOf u G) l := by rw [map_result, dataOf_map]

/-- The conditions on a table. -/
structure Gram.Symm (G : Gram) : Prop where
  comm : ∀ i < 5, ∀ j < 5, G i j = G j i
  zero : ∀ i j, 5 ≤ i ∨ 5 ≤ j → G i j = []

/-- The data of a table with the conditions of `Gram.Symm` has symmetric scalar products that vanish
beyond the five generators. -/
theorem Gram.Symm.data {G : Gram} (h : G.Symm) : (dataOf u G).Symm where
  comm i j := by
    by_cases hi : i < 5 ∧ j < 5
    · exact congrArg (linOf u) (h.comm i hi.1 j hi.2)
    · exact congrArg (linOf u) ((h.zero i j (by omega)).trans (h.zero j i (by omega)).symm)
  zero i j hi := congrArg (linOf u) (h.zero i j (.inl hi))

/-! ### The size -/

/-- The sum of the absolute values of the coefficients. -/
def size (x : Lab) : ℕ := x.coeff.sum fun _ c => c.natAbs

/-- The size of a polynomial is the sum of the absolute values of its coefficients over any set that
contains its support. -/
theorem size_eq {x : Lab} {S : Finset Exps} (h : x.coeff.support ⊆ S) :
    size x = ∑ m ∈ S, (x.coeff m).natAbs :=
  Finsupp.sum_of_support_subset _ h _ fun _ _ => Int.natAbs_zero

/-- The size of a sum is at most the sum of the sizes. -/
theorem size_add (x y : Lab) : size (x + y) ≤ size x + size y := by
  classical
  rw [size_eq (S := x.coeff.support ∪ y.coeff.support) (by
      rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add),
    size_eq (x := x) (S := x.coeff.support ∪ y.coeff.support) subset_union_left,
    size_eq (x := y) (S := x.coeff.support ∪ y.coeff.support) subset_union_right,
    ← sum_add_distrib]
  exact sum_le_sum fun m _ => Int.natAbs_add_le _ _

/-- The size of a monomial with the coefficient `c` is the absolute value of `c`. -/
theorem size_single (m : Exps) (c : ℤ) : size (.single m c) = c.natAbs :=
  Finsupp.sum_single_index Int.natAbs_zero

/-- The size of zero is zero. -/
theorem size_zero : size 0 = 0 := rfl

/-- The size of a finite sum is at most the sum of the sizes. -/
theorem size_sum {ι : Type*} (S : Finset ι) (f : ι → Lab) :
    size (∑ i ∈ S, f i) ≤ ∑ i ∈ S, size (f i) :=
  le_sum_of_subadditive size size_zero.le size_add S f

/-- The size of a product is at most the product of the sizes. -/
theorem size_mul (x y : Lab) : size (x * y) ≤ size x * size y := by
  rw [AddMonoidAlgebra.mul_def, Finsupp.sum]
  refine (size_sum _ _).trans ?_
  rw [size, Finsupp.sum, sum_mul]
  refine sum_le_sum fun m _ => ?_
  rw [Finsupp.sum]
  refine (size_sum _ _).trans ?_
  rw [size, Finsupp.sum, mul_sum]
  exact sum_le_sum fun m' _ => by rw [size_single, Int.natAbs_mul]

/-- The absolute value of a coefficient is at most the size. -/
theorem natAbs_coeff_le (x : Lab) (m : Exps) : (x.coeff m).natAbs ≤ size x := by
  by_cases h : m ∈ x.coeff.support
  · exact single_le_sum (f := fun m => (x.coeff m).natAbs) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.mp h]
    exact Nat.zero_le _

/-! ### The exponents -/

/-- The sum of the exponents of the labels. -/
def degL : Exps →+ ℤ := Finsupp.liftAddHom fun i => if i = 0 then 0 else AddMonoidHom.id ℤ

/-- The exponent of the dimension does not count in the sum of the exponents of the labels. -/
theorem degL_zero_single (e : ℤ) : degL (.single 0 e) = 0 := by
  rw [degL, Finsupp.liftAddHom_apply_single]; rfl

/-- The exponent of a label counts in full in the sum of the exponents of the labels. -/
theorem degL_single {i : ℕ} (h : i ≠ 0) (e : ℤ) : degL (.single i e) = e := by
  rw [degL, Finsupp.liftAddHom_apply_single, ite_eq_right h]; rfl

/-- The exponents are not negative, only the first `Z` labels occur, the exponent of the dimension
is at most `a`, and the sum of the exponents of the labels is at most `n`. -/
structure Ok (Z a n : ℕ) (m : Exps) : Prop where
  nonneg : ∀ i, 0 ≤ m i
  zero : ∀ i, Z < i → m i = 0
  dim : m 0 ≤ a
  deg : degL m ≤ n

/-- The bounds for the exponents add under a product of monomials. -/
theorem Ok.add {Z a n a' n' : ℕ} {m m' : Exps} (h : Ok Z a n m) (h' : Ok Z a' n' m') :
    Ok Z (a + a') (n + n') (m + m') where
  nonneg i := add_nonneg (h.nonneg i) (h'.nonneg i)
  zero i hi := by rw [Finsupp.add_apply, h.zero i hi, h'.zero i hi, add_zero]
  dim := by rw [Finsupp.add_apply, Nat.cast_add]; exact add_le_add h.dim h'.dim
  deg := by rw [map_add, Nat.cast_add]; exact add_le_add h.deg h'.deg

/-- The bounds for the exponents can be raised. -/
theorem Ok.mono {Z a n a' n' : ℕ} {m : Exps} (h : Ok Z a n m) (ha : a ≤ a') (hn : n ≤ n') :
    Ok Z a' n' m :=
  ⟨h.nonneg, h.zero, h.dim.trans (by exact_mod_cast ha), h.deg.trans (by exact_mod_cast hn)⟩

/-- The monomial without variables satisfies all bounds for the exponents. -/
theorem ok_zero (Z a n : ℕ) : Ok Z a n 0 :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, by simp, by simp⟩

/-- A bound for the exponents and for the size. -/
structure Bd (Z a n B : ℕ) (x : Lab) : Prop where
  ok : ∀ m, x.coeff m ≠ 0 → Ok Z a n m
  size : size x ≤ B

variable {Z a n B a' n' B' : ℕ} {x y : Lab}

/-- A bound of a polynomial stays true if the degree bounds and the size bound are raised. -/
theorem Bd.mono (h : Bd Z a n B x) (ha : a ≤ a') (hn : n ≤ n') (hB : B ≤ B') : Bd Z a' n' B' x :=
  ⟨fun m hm => (h.ok m hm).mono ha hn, h.size.trans hB⟩

/-- The polynomial zero satisfies every bound. -/
theorem bd_zero (Z a n B : ℕ) : Bd Z a n B 0 := ⟨fun _ h => absurd rfl h, Nat.zero_le _⟩

/-- A monomial with allowed exponents is bounded, with the absolute value of its coefficient as
size. -/
theorem bd_single {m : Exps} (h : Ok Z a n m) (c : ℤ) : Bd Z a n c.natAbs (.single m c) := by
  refine ⟨fun m' hm' => ?_, (size_single m c).le⟩
  classical
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hm'
  split_ifs at hm' with e
  · exact e ▸ h
  · exact absurd rfl hm'

/-- An integer constant is bounded, with its absolute value as size. -/
theorem bd_intCast (Z a n : ℕ) (c : ℤ) : Bd Z a n c.natAbs c := bd_single (ok_zero Z a n) c

/-- The polynomial `1` is bounded with size `1`. -/
theorem bd_one (Z a n : ℕ) : Bd Z a n 1 1 := bd_single (ok_zero Z a n) 1

/-- A sum of two polynomials with the same degree bounds has these bounds and the sum of the
sizes. -/
theorem Bd.add (h : Bd Z a n B x) (h' : Bd Z a n B' y) : Bd Z a n (B + B') (x + y) := by
  refine ⟨fun m hm => ?_, (size_add x y).trans (add_le_add h.size h'.size)⟩
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
  by_cases e : x.coeff m = 0
  · exact h'.ok m fun e' => hm (by rw [e, e', add_zero])
  · exact h.ok m e

/-- In a product the degree bounds add and the size bounds are multiplied. -/
theorem Bd.mul (h : Bd Z a n B x) (h' : Bd Z a' n' B' y) :
    Bd Z (a + a') (n + n') (B * B') (x * y) := by
  classical
  refine ⟨fun m hm => ?_, (size_mul x y).trans (Nat.mul_le_mul h.size h'.size)⟩
  rw [AddMonoidAlgebra.coeff_mul] at hm
  obtain ⟨m1, h1, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨m2, h2, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  by_cases e : m1 + m2 = m
  · exact e ▸ (h.ok m1 (Finsupp.mem_support_iff.mp h1)).add
      (h'.ok m2 (Finsupp.mem_support_iff.mp h2))
  · exact absurd (ite_eq_right e) hm

/-- The negative of a polynomial has the same bounds. -/
theorem Bd.neg (h : Bd Z a n B x) : Bd Z a n B (-x) := by
  have := (bd_intCast Z 0 0 (-1)).mul h
  rwa [Int.cast_neg, Int.cast_one, neg_one_mul, zero_add, zero_add, Int.natAbs_neg, Int.natAbs_one,
    one_mul] at this

/-- A finite sum of polynomials with the same degree bounds has these bounds and the sum of the
sizes. -/
theorem bd_sum {ι : Type*} (S : Finset ι) {f : ι → Lab} {B : ι → ℕ}
    (h : ∀ i ∈ S, Bd Z a n (B i) (f i)) : Bd Z a n (∑ i ∈ S, B i) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact bd_zero ..
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i S)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- A sum over a list of polynomials with the same degree bounds has these bounds and the sum of the
sizes. -/
theorem bd_list {ι : Type*} (l : List ι) {f : ι → Lab} {B : ι → ℕ}
    (h : ∀ i ∈ l, Bd Z a n (B i) (f i)) : Bd Z a n (l.map B).sum (l.map f).sum := by
  induction l with
  | nil => exact bd_zero ..
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- A variable up to `Z` satisfies the bounds for the exponents with degree one, in the dimension if
it is the variable `0` and else in the labels. -/
theorem ok_X {i : ℕ} (hi : i ≤ Z) : Ok Z (if i = 0 then 1 else 0) (if i = 0 then 0 else 1)
    (.single i 1) := by
  classical
  refine ⟨fun j => ?_, fun j hj => ?_, ?_, ?_⟩
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · rw [Finsupp.single_apply, ite_eq_right (by omega)]
  · rw [Finsupp.single_apply]; split_ifs <;> simp
  · split_ifs with h
    · rw [h, degL_zero_single, Nat.cast_zero]
    · rw [degL_single h, Nat.cast_one]

/-- The dimension has degree one in the dimension, degree zero in the labels and size one. -/
theorem bd_dim (Z : ℕ) : Bd Z 1 0 1 (X 0 : Labˣ) := bd_single (ok_X (Nat.zero_le Z)) 1

/-- A linear form in the labels. -/
theorem bd_linOf {l : List (ℕ × ℤ)} (h : ∀ e ∈ l, e.1 ≤ Z) :
    Bd Z 0 1 (l.map fun e => e.2.natAbs).sum (linOf X l) := by
  refine bd_list l fun e he => ?_
  have h1 := bd_intCast Z 0 0 e.2
  split_ifs with h2
  · simpa using h1.mul (bd_one Z 0 1)
  · have h3 : Bd Z 0 1 1 (X e.1 : Labˣ) := by
      have := bd_single (ok_X (h e he)) 1
      rwa [ite_eq_right h2, ite_eq_right h2] at this
    simpa using h1.mul h3

end

end QED.FourLoop.LineTrace

end
