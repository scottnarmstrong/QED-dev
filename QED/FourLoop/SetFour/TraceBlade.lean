/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Antisymmetric products of slashed vectors

Let `g a`, `a < D`, be elements of an algebra with `g a * g b + g b * g a = -2 δ_ab`, and let
`slash v = ∑ v a • g a`. Every element of the exterior algebra over the vectors has a value in the
algebra, `blade`: the antisymmetric product. This file has the rules by which a trace of a word is
computed for any number `D` of directions.

* `slash_mul_blade`: a slash from the left is the exterior product plus the contraction;
* `blade_mul_slash`: the same from the right;
* `sum_blade`: `∑ a, g a * B * g a = (-1)^(r+1) (D - 2 r) B` for a product `B` of `r` vectors;
* `trace_blade`: a trace vanishes on products of `r` vectors, `0 < r`, except `r = D` odd.
-/

@[expose] public section

open CliffordAlgebra

namespace QED.FourLoop.TraceBlade

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {D : ℕ}

/-- The bilinear form `-∑ v a * w a`. -/
def form (R : Type*) [CommRing R] (D : ℕ) : LinearMap.BilinForm R (Fin D → R) :=
  LinearMap.mk₂ R (fun v w => -∑ a, v a * w a)
    (fun _ _ _ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_neg])
    (fun _ _ _ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add])
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_neg, mul_left_comm])

theorem form_apply (v w : Fin D → R) : form R D v w = -∑ a, v a * w a := rfl

theorem form_comm (v w : Fin D → R) : form R D v w = form R D w v := by
  simp only [form_apply, mul_comm]

/-- The quadratic form `-∑ v a ^ 2`. -/
abbrev quad (R : Type*) [CommRing R] (D : ℕ) : QuadraticForm R (Fin D → R) :=
  (form R D).toQuadraticMap

/-- The exterior algebra over the vectors. -/
abbrev Ext (R : Type*) [CommRing R] (D : ℕ) := ExteriorAlgebra R (Fin D → R)

/-- A vector as an element of the exterior algebra. -/
abbrev vec (v : Fin D → R) : Ext R D := ExteriorAlgebra.ι R v

/-- The contraction with a vector. -/
def cut (v : Fin D → R) : Ext R D →ₗ[R] Ext R D :=
  contractLeft (Q := (0 : QuadraticForm R (Fin D → R))) (form R D v)

theorem cut_vec_mul (v w : Fin D → R) (x : Ext R D) :
    cut v (vec w * x) = form R D v w • x - vec w * cut v x := contractLeft_ι_mul _ _ _

theorem cut_one (v : Fin D → R) : cut v (1 : Ext R D) = 0 :=
  contractLeft_one (Q := (0 : QuadraticForm R (Fin D → R))) _

theorem cut_cut (v : Fin D → R) (x : Ext R D) : cut v (cut v x) = 0 :=
  contractLeft_contractLeft _ _

theorem cut_comm (v w : Fin D → R) (x : Ext R D) : cut v (cut w x) = -cut w (cut v x) :=
  contractLeft_comm _ _ _

theorem vec_anti (v w : Fin D → R) (x : Ext R D) :
    vec v * (vec w * x) = -(vec w * (vec v * x)) := by
  rw [← mul_assoc, ← mul_assoc, ← neg_mul,
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)]

/-- The product of a list of vectors in the exterior algebra. -/
def wedge (l : List (Fin D → R)) : Ext R D := (l.map vec).prod

theorem wedge_cons (v : Fin D → R) (l : List (Fin D → R)) : wedge (v :: l) = vec v * wedge l := by
  rw [wedge, List.map_cons, List.prod_cons, wedge]

/-- The sign `(-1) ^ r` on products of `r` vectors. -/
def flip : Ext R D →ₗ[R] Ext R D :=
  (involute (Q := (0 : QuadraticForm R (Fin D → R)))).toLinearMap

theorem flip_vec_mul (v : Fin D → R) (x : Ext R D) : flip (vec v * x) = -(vec v * flip x) := by
  change involute (ι _ v * x) = -(ι _ v * involute x)
  rw [map_mul, involute_ι, neg_mul]

theorem flip_one : flip (1 : Ext R D) = 1 := map_one (involute (Q := (0 : QuadraticForm R _)))

theorem induct {p : Ext R D → Prop} (h1 : p 1) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ (c : R) x, p x → p (c • x)) (hv : ∀ v x, p x → p (vec v * x)) (x : Ext R D) : p x :=
  left_induction (0 : QuadraticForm R (Fin D → R)) (P := p)
    (fun r => by rw [Algebra.algebraMap_eq_smul_one]; exact hs r 1 h1) ha
    (fun x m h => hv m x h) x

theorem form_change : (form R D).toQuadraticMap = quad R D - 0 := (sub_zero _).symm

/-- Induction by the product with a slash, in place of the exterior product. -/
theorem induct_slash {p : Ext R D → Prop} (h1 : p 1) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ (c : R) x, p x → p (c • x)) (hv : ∀ v x, p x → p (vec v * x + cut v x))
    (x : Ext R D) : p x := by
  have h (c : CliffordAlgebra (quad R D)) :
      p (changeForm (changeForm.neg_proof (form_change (R := R) (D := D))) c) := by
    induction c using left_induction with
    | algebraMap r =>
      rw [changeForm_algebraMap, Algebra.algebraMap_eq_smul_one]
      exact hs r 1 h1
    | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
    | ι_mul x m hx =>
      rw [changeForm_ι_mul, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, sub_neg_eq_add]
      exact hv m _ hx
  have h2 := h (changeForm form_change x)
  have h3 := (changeFormEquiv (form_change (R := R) (D := D))).symm_apply_apply x
  exact h3 ▸ h2

theorem cut_flip (v : Fin D → R) (x : Ext R D) : cut v (flip x) = -flip (cut v x) := by
  induction x using induct with
  | h1 => rw [flip_one, cut_one, map_zero, neg_zero]
  | ha x y hx hy => simp only [map_add, hx, hy, neg_add]
  | hs c x hx => simp only [map_smul, hx, smul_neg]
  | hv w x hx =>
    rw [flip_vec_mul, map_neg, cut_vec_mul, cut_vec_mul, hx, map_sub, map_smul, flip_vec_mul]
    simp only [mul_neg]

/-- The product with a slash from the right, in the exterior algebra. -/
def rightOp (v : Fin D → R) (x : Ext R D) : Ext R D := vec v * flip x - cut v (flip x)

theorem rightOp_add (v : Fin D → R) (x y : Ext R D) :
    rightOp v (x + y) = rightOp v x + rightOp v y := by
  simp only [rightOp, map_add, mul_add]
  abel

theorem rightOp_left (v m : Fin D → R) (x : Ext R D) :
    rightOp v (vec m * x + cut m x) = vec m * rightOp v x + cut m (rightOp v x) := by
  have h : flip (cut m x) = -cut m (flip x) := by rw [cut_flip, neg_neg]
  simp only [rightOp, map_add, map_sub, flip_vec_mul, h, mul_add, mul_sub, map_neg, mul_neg,
    cut_vec_mul, vec_anti v m, cut_comm v m, form_comm v m]
  abel

theorem flip_flip (x : Ext R D) : flip (flip x) = x :=
  involute_involute (Q := (0 : QuadraticForm R (Fin D → R))) x

theorem vec_vec (v : Fin D → R) (x : Ext R D) : vec v * (vec v * x) = 0 := by
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

theorem vec_mul_flip (v : Fin D → R) (x : Ext R D) : vec v * flip x = x * vec v := by
  induction x using induct with
  | h1 => rw [flip_one, mul_one, one_mul]
  | ha x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | hs c x hx => rw [map_smul, mul_smul_comm, smul_mul_assoc, hx]
  | hv m x hx => rw [flip_vec_mul, mul_neg, vec_anti, neg_neg, hx, mul_assoc]

theorem rightOp_eq (v : Fin D → R) (x : Ext R D) : rightOp v x = x * vec v + flip (cut v x) := by
  rw [rightOp, vec_mul_flip, cut_flip, sub_neg_eq_add]

/-- The contraction from the right, on a product of vectors, one factor after the other. -/
theorem flip_cut_vec_mul (v w : Fin D → R) (x : Ext R D) :
    flip (cut v (vec w * x)) = form R D v w • flip x + vec w * flip (cut v x) := by
  rw [cut_vec_mul, map_sub, map_smul, flip_vec_mul, sub_neg_eq_add]

/-- `∑ a, e_a ∧ (e_a ⌋ x)`, with the sign that makes it the number of vectors. -/
def euler (x : Ext R D) : Ext R D :=
  -∑ a : Fin D, vec (Pi.single a 1) * cut (Pi.single a 1) x

theorem form_single (a : Fin D) (v : Fin D → R) : form R D (Pi.single a 1) v = -v a := by
  rw [form_apply, Finset.sum_eq_single a (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, one_mul]

theorem vec_eq_sum (v : Fin D → R) : vec v = ∑ a : Fin D, v a • vec (Pi.single a (1 : R)) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [vec, map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem euler_vec_mul (v : Fin D → R) (x : Ext R D) :
    euler (vec v * x) = vec v * x + vec v * euler x := by
  simp only [euler, cut_vec_mul, form_single, mul_sub, Finset.sum_sub_distrib, neg_smul, mul_neg,
    mul_smul_comm, Finset.sum_neg_distrib, vec_anti _ v, Finset.mul_sum, ← smul_mul_assoc]
  rw [← Finset.sum_mul, ← vec_eq_sum]
  abel

theorem euler_wedge (l : List (Fin D → R)) : euler (wedge l) = (l.length : R) • wedge l := by
  induction l with
  | nil => simp only [wedge, euler, List.map_nil, List.prod_nil, cut_one, mul_zero,
      Finset.sum_const_zero, neg_zero, List.length_nil, Nat.cast_zero, zero_smul]
  | cons v l h => rw [wedge_cons, euler_vec_mul, h, List.length_cons, Nat.cast_succ, add_smul,
      one_smul, mul_smul_comm, add_comm]

theorem flip_wedge (l : List (Fin D → R)) : flip (wedge l) = (-1 : R) ^ l.length • wedge l := by
  induction l with
  | nil => rw [List.length_nil, pow_zero, one_smul]; exact flip_one
  | cons v l h => rw [wedge_cons, flip_vec_mul, h, List.length_cons, pow_succ, mul_neg_one,
      neg_smul, mul_smul_comm]

/-- The matrices of the directions. -/
structure Gammas (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (D : ℕ) where
  g : Fin D → A
  sq : ∀ a, g a * g a = -1
  swap : ∀ {a b}, a ≠ b → g a * g b = -(g b * g a)

namespace Gammas

variable (G : Gammas R A D)

/-- The slashed vector. -/
def slash : (Fin D → R) →ₗ[R] A where
  toFun v := ∑ a, v a • G.g a
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

theorem slash_apply (v : Fin D → R) : G.slash v = ∑ a, v a • G.g a := rfl

theorem slash_single (a : Fin D) : G.slash (Pi.single a 1) = G.g a := by
  rw [slash_apply, Finset.sum_eq_single a (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, one_smul]

theorem anti (a b : Fin D) : G.g a * G.g b + G.g b * G.g a = if a = b then -2 else 0 := by
  split_ifs with h
  · subst h
    rw [G.sq]
    norm_num
  · rw [G.swap h, neg_add_cancel]

theorem slash_anti (v w : Fin D → R) :
    G.slash v * G.slash w + G.slash w * G.slash v = algebraMap R A (2 * form R D v w) := by
  have h : G.slash v * G.slash w + G.slash w * G.slash v =
      ∑ a, ∑ b, (v a * w b) • (G.g a * G.g b + G.g b * G.g a) := by
    simp only [slash_apply, Finset.sum_mul_sum, smul_add, Finset.sum_add_distrib,
      smul_mul_smul_comm]
    congr 1
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [h]
  simp only [G.anti, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul, form_apply, Algebra.algebraMap_eq_smul_one, mul_neg, neg_smul, mul_comm,
    mul_smul, ← smul_neg]
  congr 1
  rw [ofNat_smul_eq_nsmul, two_nsmul]
  norm_num

variable [Invertible (2 : R)]

theorem slash_sq (v : Fin D → R) : G.slash v * G.slash v = algebraMap R A (quad R D v) := by
  have h := congrArg ((⅟2 : R) • ·) (G.slash_anti v v)
  simp only [← two_smul R, smul_smul, invOf_mul_self, one_smul, Algebra.algebraMap_eq_smul_one,
    invOf_mul_cancel_left] at h
  rw [h, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The Clifford algebra in the algebra of the matrices. -/
def rep : CliffordAlgebra (quad R D) →ₐ[R] A := lift (quad R D) ⟨G.slash, G.slash_sq⟩

theorem rep_ι (v : Fin D → R) : G.rep (ι (quad R D) v) = G.slash v := lift_ι_apply _ _ _

/-- **The antisymmetric product.** -/
def blade : Ext R D →ₗ[R] A :=
  G.rep.toLinearMap ∘ₗ changeForm (Q := (0 : QuadraticForm R (Fin D → R))) form_change

theorem blade_one : G.blade 1 = 1 := by
  change G.rep (changeForm _ 1) = 1
  rw [changeForm_one, map_one]

theorem blade_vec_mul (v : Fin D → R) (x : Ext R D) :
    G.blade (vec v * x) = G.slash v * G.blade x - G.blade (cut v x) := by
  change G.rep (changeForm _ (ι _ v * x)) = _ * G.rep (changeForm _ x) - G.rep (changeForm _ _)
  rw [changeForm_ι_mul, map_sub, map_mul, rep_ι, cut, changeForm_contractLeft]

/-- **A slash from the left.** -/
theorem slash_mul_blade (v : Fin D → R) (x : Ext R D) :
    G.slash v * G.blade x = G.blade (vec v * x) + G.blade (cut v x) := by
  rw [blade_vec_mul, sub_add_cancel]

/-- **A slash from the right.** -/
theorem blade_mul_slash (v : Fin D → R) (x : Ext R D) :
    G.blade x * G.slash v = G.blade (rightOp v x) := by
  induction x using induct_slash with
  | h1 =>
    have h := G.blade_vec_mul v 1
    rw [cut_one, map_zero, sub_zero] at h
    rw [rightOp, flip_one, cut_one, sub_zero, h, blade_one, one_mul, mul_one]
  | ha x y hx hy =>
    rw [map_add, add_mul, hx, hy, ← map_add, rightOp_add]
  | hs c x hx =>
    rw [map_smul, smul_mul_assoc, hx, ← map_smul]
    simp only [rightOp, map_smul, mul_smul_comm, smul_sub]
  | hv m x hx => rw [rightOp_left, map_add, ← slash_mul_blade, mul_assoc, hx, map_add,
      ← slash_mul_blade]

/-! ### The sum over one index -/

theorem sum_blade_eq (x : Ext R D) : ∑ a, G.g a * G.blade x * G.g a =
    -((D : R) • G.blade (flip x)) + (2 : R) • G.blade (euler (flip x)) := by
  have h (a : Fin D) : G.g a * G.blade x * G.g a = -G.blade (flip x) -
      (2 : R) • G.blade (vec (Pi.single a 1) * cut (Pi.single a 1) (flip x)) := by
    have h1 := G.slash_mul_blade (Pi.single a 1) (rightOp (Pi.single a 1) x)
    have h2 := G.slash_mul_blade (Pi.single a 1) (cut (Pi.single a 1) (flip x))
    have h3 := G.slash_mul_blade (Pi.single a 1) (flip x)
    have h4 := G.blade_mul_slash (Pi.single a 1) x
    rw [slash_single] at h1 h2 h3 h4
    have h5 : G.blade (cut (Pi.single a 1) (cut (Pi.single a 1) (flip x))) = 0 := by
      rw [cut_cut, map_zero]
    rw [h5, add_zero] at h2
    rw [mul_assoc, h4, rightOp, map_sub, mul_sub, h2, ← sub_eq_iff_eq_add.mpr h3, mul_sub,
      ← mul_assoc, G.sq, h2, two_smul]
    noncomm_ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum, ← map_sum]
  rw [euler, map_neg, smul_neg, sub_eq_add_neg, smul_neg, Nat.cast_smul_eq_nsmul]

/-- **The sum over an index around a product of vectors.** -/
theorem sum_blade (l : List (Fin D → R)) : ∑ a, G.g a * G.blade (wedge l) * G.g a =
    ((-1) ^ (l.length + 1) * (D - 2 * l.length) : R) • G.blade (wedge l) := by
  rw [sum_blade_eq, flip_wedge]
  have h : euler ((-1 : R) ^ l.length • wedge l) = (-1 : R) ^ l.length • euler (wedge l) := by
    simp only [euler, map_smul, mul_smul_comm, ← Finset.smul_sum, smul_neg]
  rw [h, euler_wedge]
  simp only [map_smul]
  module

/-- **The sum of an open index with the matrix on its right**, for a product of vectors. -/
theorem sum_open (l : List (Fin D → R)) :
    ∑ a, G.blade (wedge l * vec (Pi.single a 1)) * G.g a =
      (-(D - l.length) : R) • G.blade (wedge l) := by
  have h (a : Fin D) : G.blade (wedge l * vec (Pi.single a 1)) * G.g a = -G.blade (wedge l) -
      G.blade (vec (Pi.single a 1) * cut (Pi.single a 1) (wedge l)) := by
    have h1 := G.blade_mul_slash (Pi.single a 1) (wedge l * vec (Pi.single a 1))
    rw [slash_single] at h1
    rw [h1, rightOp, ← vec_mul_flip, flip_vec_mul, flip_flip, mul_neg, vec_vec, neg_zero, zero_sub]
    simp only [map_neg, neg_neg, cut_vec_mul, form_single, Pi.single_eq_same, neg_smul, one_smul,
      map_sub]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← map_sum]
  have h2 := congrArg G.blade (euler_wedge l)
  rw [euler, map_neg, map_smul] at h2
  rw [sub_eq_add_neg, h2, ← Nat.cast_smul_eq_nsmul R]
  module

/-! ### The trace -/

/-- **A trace vanishes on products of `r` vectors**, `0 < r`, unless `r = D` is odd. -/
theorem trace_blade [IsDomain R] [CharZero R] (τ : A →ₗ[R] R) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (l : List (Fin D → R)) (h0 : l.length ≠ 0) (hD : Even l.length ∨ l.length ≠ D) :
    τ (G.blade (wedge l)) = 0 := by
  have h := congrArg τ (G.sum_blade l)
  have h1 (a : Fin D) : τ (G.g a * G.blade (wedge l) * G.g a) = -τ (G.blade (wedge l)) := by
    rw [hτ, ← mul_assoc, G.sq, neg_one_mul, map_neg]
  rw [map_sum, map_smul, smul_eq_mul] at h
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h0' : (l.length : R) ≠ 0 := Nat.cast_ne_zero.mpr h0
  rcases Nat.even_or_odd l.length with he | ho
  · rw [pow_succ, he.neg_one_pow] at h
    have h2 : 2 * (l.length : R) * τ (G.blade (wedge l)) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero h0')
  · have hD' : (D : R) - l.length ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne
      (hD.resolve_left (Nat.not_even_iff_odd.mpr ho)).symm)
    rw [pow_succ, ho.neg_one_pow] at h
    have h2 : 2 * ((D : R) - l.length) * τ (G.blade (wedge l)) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hD')

end Gammas

end QED.FourLoop.TraceBlade

end
