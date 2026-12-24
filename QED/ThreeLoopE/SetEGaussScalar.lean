/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLift
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The Gaussian mean as a map on polynomials in the scalar products

This file is independent of the family. A polynomial in the scalar products `u_a = k_a·p` (up to
sign), `q_ab = k_a·k_b` and in `d` is written in the same ten variables as the means `s_a` and the
half covariances `c_ab`: the variable `s_a` stands for `u_a` and `c_ab` for `q_ab`.

The insertions of the nine scalar products are commuting first-order operators (`gLet`). They define
the Gaussian mean `gE` as a linear map with `gE (x P) = gLet x (gE P)`. The operator `gOp L e i` is
the insertion of the polynomial `gDen L e i`, so that `gOpPow L e k = gE (∏ Dᵢ ^ kᵢ)` (`gE_gScal`).
The gradings of `gE` are in `SetEGaussGrade.lean`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEGauss

open MvPolynomial QED.Algebra.IBPCert

/-! ### Linear and bilinear forms in the variables -/

/-- The mean of `v·k`. -/
noncomputable def gSv (v : Fin 3 → ℤ) : MvPolynomial (Fin 10) ℤ := ∑ j, C (v j) * gVarS j

/-- The half covariance of `v·k` and `w·k`. -/
noncomputable def gCv (v w : Fin 3 → ℤ) : MvPolynomial (Fin 10) ℤ :=
  ∑ j, ∑ k, C (v j) * C (w k) * gVarC j k

/-- The basis vectors. -/
def gBas (a : Fin 3) : Fin 3 → ℤ := fun b => if b = a then 1 else 0

theorem gVarC_comm (j k : Fin 3) : gVarC j k = gVarC k j := by
  fin_cases j <;> fin_cases k <;> rfl

theorem gCv_comm (v w : Fin 3 → ℤ) : gCv v w = gCv w v := by
  unfold gCv
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [gVarC_comm k j]; ring

theorem gSv_bas (a : Fin 3) : gSv (gBas a) = gVarS a := by
  fin_cases a <;> simp [gSv, gBas]

theorem gCv_bas (a b : Fin 3) : gCv (gBas a) (gBas b) = gVarC a b := by
  fin_cases a <;> fin_cases b <;> simp [gCv, gBas]

/-- Nine quantities indexed by the variables `s_a`, `c_ab`, and one for `d`. -/
def gTen {M : Type*} (s : Fin 3 → M) (c : Fin 3 → Fin 3 → M) (z : M) : Fin 10 → M :=
  ![s 0, s 1, s 2, c 0 0, c 0 1, c 0 2, c 1 1, c 1 2, c 2 2, z]

/-- The variables as a family of this form. -/
theorem gX_eq_ten : (X : Fin 10 → MvPolynomial (Fin 10) ℤ) =
    gTen (fun a => gSv (gBas a)) (fun a b => gCv (gBas a) (gBas b)) (X 9) := by
  ext1 x; simp only [gSv_bas, gCv_bas]; fin_cases x <;> rfl

theorem gTen_forall {M : Type*} {p : Fin 10 → M → Prop} {s : Fin 3 → M} {c : Fin 3 → Fin 3 → M}
    {z : M} : (∀ x, p x (gTen s c z x)) ↔ (p 0 (s 0) ∧ p 1 (s 1) ∧ p 2 (s 2) ∧ p 3 (c 0 0) ∧
      p 4 (c 0 1) ∧ p 5 (c 0 2) ∧ p 6 (c 1 1) ∧ p 7 (c 1 2) ∧ p 8 (c 2 2) ∧ p 9 z) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ x
    fin_cases x <;> assumption

/-! ### The insertions of the scalar products -/

/-- The derivation part of the insertion of `(v·k) (w·k)`. -/
noncomputable def gDQ (v w : Fin 3 → ℤ) :
    Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ) :=
  mkDerivation ℤ (gTen (fun a => gCv v (gBas a) * gSv w + gCv w (gBas a) * gSv v)
    (fun a b => gCv v (gBas a) * gCv w (gBas b) + gCv w (gBas a) * gCv v (gBas b)) 0)

/-- The derivation part of the insertion of `v·p`. -/
noncomputable def gDU (v : Fin 3 → ℤ) :
    Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ) :=
  mkDerivation ℤ (gTen (fun a => gCv v (gBas a)) (fun _ _ => 0) 0)

theorem gDQ_X (v w : Fin 3 → ℤ) (x : Fin 10) : gDQ v w (X x) =
    gTen (fun a => gCv v (gBas a) * gSv w + gCv w (gBas a) * gSv v)
      (fun a b => gCv v (gBas a) * gCv w (gBas b) + gCv w (gBas a) * gCv v (gBas b)) 0 x :=
  mkDerivation_X _ _ _

theorem gDU_X (v : Fin 3 → ℤ) (x : Fin 10) :
    gDU v (X x) = gTen (fun a => gCv v (gBas a)) (fun _ _ => 0) 0 x := mkDerivation_X _ _ _

theorem gCv_right (v z : Fin 3 → ℤ) : gCv v z = ∑ a, C (z a) * gCv v (gBas a) := by
  simp [gCv, gBas, Fin.sum_univ_three]; ring

theorem gCv_both (z t : Fin 3 → ℤ) :
    gCv z t = ∑ a, ∑ b, C (z a) * C (t b) * gCv (gBas a) (gBas b) := by
  simp only [gCv_bas]; rfl

private theorem der_C_mul (D : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ))
    (n : ℤ) (P : MvPolynomial (Fin 10) ℤ) : D (C n * P) = C n * D P := by
  rw [Derivation.leibniz, show D (C n) = 0 from D.map_algebraMap n]; simp

theorem gDQ_gVarS (v w : Fin 3 → ℤ) (a : Fin 3) :
    gDQ v w (gVarS a) = gCv v (gBas a) * gSv w + gCv w (gBas a) * gSv v := by
  unfold gVarS; rw [gDQ_X]; fin_cases a <;> rfl

theorem gDQ_gVarC (v w : Fin 3 → ℤ) (a b : Fin 3) : gDQ v w (gVarC a b) =
    gCv v (gBas a) * gCv w (gBas b) + gCv w (gBas a) * gCv v (gBas b) := by
  unfold gVarC; rw [gDQ_X]; fin_cases a <;> fin_cases b <;> simp [gTen] <;> ring

theorem gDU_gVarS (v : Fin 3 → ℤ) (a : Fin 3) : gDU v (gVarS a) = gCv v (gBas a) := by
  unfold gVarS; rw [gDU_X]; fin_cases a <;> rfl

theorem gDU_gVarC (v : Fin 3 → ℤ) (a b : Fin 3) : gDU v (gVarC a b) = 0 := by
  unfold gVarC; rw [gDU_X]; fin_cases a <;> fin_cases b <;> rfl

theorem gDQ_gSv (v w z : Fin 3 → ℤ) :
    gDQ v w (gSv z) = gCv v z * gSv w + gCv w z * gSv v := by
  rw [gCv_right v z, gCv_right w z, gSv, map_sum]
  simp only [der_C_mul, gDQ_gVarS, Fin.sum_univ_three]; ring

theorem gDQ_gCv (v w z t : Fin 3 → ℤ) :
    gDQ v w (gCv z t) = gCv v z * gCv w t + gCv w z * gCv v t := by
  rw [gCv_right v z, gCv_right w z, gCv_right v t, gCv_right w t, gCv]
  simp only [map_sum, mul_assoc, der_C_mul, gDQ_gVarC]
  simp only [Fin.sum_univ_three]; ring

theorem gDU_gSv (v z : Fin 3 → ℤ) : gDU v (gSv z) = gCv v z := by
  rw [gCv_right v z, gSv, map_sum]
  simp only [der_C_mul, gDU_gVarS]

theorem gDU_gCv (v z t : Fin 3 → ℤ) : gDU v (gCv z t) = 0 := by
  simp only [gCv, map_sum, mul_assoc, der_C_mul, gDU_gVarC, mul_zero, Finset.sum_const_zero]

theorem gDQ_d (v w : Fin 3 → ℤ) : gDQ v w (X 9) = 0 := gDQ_X v w 9

theorem gDU_d (v : Fin 3 → ℤ) : gDU v (X 9) = 0 := gDU_X v 9

/-- The first-order operator `P ↦ a P + D P`. -/
noncomputable def gFst (a : MvPolynomial (Fin 10) ℤ)
    (D : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ)) :
    Module.End ℤ (MvPolynomial (Fin 10) ℤ) := LinearMap.mulLeft ℤ a + (D : _ →ₗ[ℤ] _)

theorem gFst_apply (a : MvPolynomial (Fin 10) ℤ)
    (D : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ))
    (P : MvPolynomial (Fin 10) ℤ) : gFst a D P = a * P + D P := rfl

/-- The insertion of `(v·k) (w·k)`. -/
noncomputable def gInQ (v w : Fin 3 → ℤ) : Module.End ℤ (MvPolynomial (Fin 10) ℤ) :=
  gFst (X 9 * gCv v w - gSv v * gSv w) (gDQ v w)

/-- The insertion of `v·p`. -/
noncomputable def gInU (v : Fin 3 → ℤ) : Module.End ℤ (MvPolynomial (Fin 10) ℤ) :=
  gFst (-gSv v) (gDU v)

/-- Two first-order operators commute if they do so on the variables. -/
theorem gFst_comm {a b : MvPolynomial (Fin 10) ℤ}
    {D E : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ)} (h : D b = E a)
    (hX : ∀ x, D (E (X x)) = E (D (X x))) : gFst a D * gFst b E = gFst b E * gFst a D := by
  have h0 : ⁅D, E⁆ = 0 := derivation_ext fun x => by
    rw [Derivation.commutator_apply, hX, sub_self]; rfl
  refine LinearMap.ext fun P => ?_
  have h1 : D (E P) = E (D P) := by
    have := congrArg (fun F => F P) h0
    simpa [Derivation.commutator_apply, sub_eq_zero] using this
  simp only [Module.End.mul_apply, gFst_apply, map_add, Derivation.leibniz, smul_eq_mul, h1, h]
  ring

theorem gInQ_comm (v w v' w' : Fin 3 → ℤ) : gInQ v w * gInQ v' w' = gInQ v' w' * gInQ v w := by
  refine gFst_comm ?_ ?_
  · simp only [map_sub, Derivation.leibniz, gDQ_gCv, gDQ_gSv, gDQ_d, smul_eq_mul]
    rw [gCv_comm v' v, gCv_comm v' w, gCv_comm w' v, gCv_comm w' w]; ring
  · rw [gX_eq_ten]
    refine (gTen_forall (p := fun _ y => gDQ v w (gDQ v' w' y) = gDQ v' w' (gDQ v w y))).2 ?_
    simp only [gDQ_gCv, gDQ_gSv, gDQ_d, map_add, Derivation.leibniz, smul_eq_mul, map_zero]
    rw [gCv_comm v' v, gCv_comm v' w, gCv_comm w' v, gCv_comm w' w]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> ring

theorem gInQ_gInU_comm (v w z : Fin 3 → ℤ) : gInQ v w * gInU z = gInU z * gInQ v w := by
  refine gFst_comm ?_ ?_
  · simp only [map_sub, map_neg, Derivation.leibniz, gDQ_gSv, gDU_gSv, gDU_gCv, gDU_d,
      smul_eq_mul]
    rw [gCv_comm z v, gCv_comm z w]; ring
  · rw [gX_eq_ten]
    refine (gTen_forall (p := fun _ y => gDQ v w (gDU z y) = gDU z (gDQ v w y))).2 ?_
    simp only [gDQ_gCv, gDQ_gSv, gDQ_d, gDU_gSv, gDU_gCv, gDU_d, map_add, Derivation.leibniz,
      smul_eq_mul, map_zero]
    rw [gCv_comm z v, gCv_comm z w]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> ring

theorem gInU_comm (v w : Fin 3 → ℤ) : gInU v * gInU w = gInU w * gInU v := by
  refine gFst_comm ?_ ?_
  · simp only [map_neg, gDU_gSv]; rw [gCv_comm]
  · rw [gX_eq_ten]
    refine (gTen_forall (p := fun _ y => gDU v (gDU w y) = gDU w (gDU v y))).2 ?_
    simp [gDU_gSv, gDU_gCv, gDU_d]

/-- The insertions of the nine scalar products, and the product with `d`. -/
noncomputable def gLet : Fin 10 → Module.End ℤ (MvPolynomial (Fin 10) ℤ) :=
  gTen (fun a => gInU (gBas a)) (fun a b => gInQ (gBas a) (gBas b)) (gFst (X 9) 0)

theorem gLet_comm (x y : Fin 10) : gLet x * gLet y = gLet y * gLet x := by
  have hd : ∀ v w, gInQ v w * gFst (X 9) 0 = gFst (X 9) 0 * gInQ v w := fun v w =>
    gFst_comm (by simp [gDQ_d]) (by simp)
  have hd' : ∀ v, gInU v * gFst (X 9) 0 = gFst (X 9) 0 * gInU v := fun v =>
    gFst_comm (by simp [gDU_d]) (by simp)
  revert x
  refine (gTen_forall (p := fun _ A => A * gLet y = gLet y * A)).2 ?_
  revert y
  have key : ∀ A : Module.End ℤ (MvPolynomial (Fin 10) ℤ), (∀ v, A * gInU v = gInU v * A) →
      (∀ v w, A * gInQ v w = gInQ v w * A) → A * gFst (X 9) 0 = gFst (X 9) 0 * A →
      ∀ y, A * gLet y = gLet y * A := fun A h1 h2 h3 =>
    (gTen_forall (p := fun _ B => A * B = B * A)).2
      ⟨h1 _, h1 _, h1 _, h2 _ _, h2 _ _, h2 _ _, h2 _ _, h2 _ _, h2 _ _, h3⟩
  have kU : ∀ v y, gInU v * gLet y = gLet y * gInU v := fun v =>
    key _ (gInU_comm v) (fun _ _ => (gInQ_gInU_comm _ _ _).symm) (hd' v)
  have kQ : ∀ v w y, gInQ v w * gLet y = gLet y * gInQ v w := fun v w =>
    key _ (gInQ_gInU_comm v w) (gInQ_comm v w) (hd v w)
  have kd : ∀ y, gFst (X 9) 0 * gLet y = gLet y * gFst (X 9) 0 :=
    key _ (fun v => (hd' v).symm) (fun v w => (hd v w).symm) rfl
  exact fun y => ⟨kU _ y, kU _ y, kU _ y, kQ _ _ y, kQ _ _ y, kQ _ _ y, kQ _ _ y, kQ _ _ y,
    kQ _ _ y, kd y⟩

/-! ### The Gaussian mean -/

/-- The commutative algebra generated by the insertions. -/
noncomputable def gAlg : Subalgebra ℤ (Module.End ℤ (MvPolynomial (Fin 10) ℤ)) :=
  Algebra.adjoin ℤ (Set.range gLet)

instance : IsMulCommutative gAlg := Algebra.isMulCommutative_adjoin ℤ (by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _; exact gLet_comm x y)

open scoped IsMulCommutative in
/-- The insertion of a polynomial in the scalar products and `d`. -/
noncomputable def gEnd : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] Module.End ℤ (MvPolynomial (Fin 10) ℤ) :=
  gAlg.val.comp (aeval fun x => (⟨gLet x, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : gAlg))

open scoped IsMulCommutative in
theorem gEnd_X (x : Fin 10) : gEnd (X x) = gLet x := by simp [gEnd]

/-- **The Gaussian mean** of a polynomial in the scalar products and `d`. -/
noncomputable def gE : MvPolynomial (Fin 10) ℤ →ₗ[ℤ] MvPolynomial (Fin 10) ℤ :=
  LinearMap.applyₗ (1 : MvPolynomial (Fin 10) ℤ) ∘ₗ gEnd.toLinearMap

theorem gE_apply (P : MvPolynomial (Fin 10) ℤ) : gE P = gEnd P 1 := rfl

theorem gE_mul (P Q : MvPolynomial (Fin 10) ℤ) : gE (P * Q) = gEnd P (gE Q) := by
  rw [gE_apply, gE_apply, map_mul]; rfl

theorem gE_one : gE 1 = 1 := by rw [gE_apply, map_one gEnd]; rfl

theorem gE_X_mul (x : Fin 10) (Q : MvPolynomial (Fin 10) ℤ) : gE (X x * Q) = gLet x (gE Q) := by
  rw [gE_mul, gEnd_X]

theorem gEnd_d (P : MvPolynomial (Fin 10) ℤ) : gEnd (X 9) P = X 9 * P := by
  rw [gEnd_X]; exact (add_zero _)

theorem gEnd_C (n : ℤ) (P : MvPolynomial (Fin 10) ℤ) : gEnd (C n) P = C n * P := by
  have : gEnd (C n) = algebraMap ℤ _ n := gEnd.commutes n
  rw [this, Module.algebraMap_end_apply, C_mul']

/-- Polynomials in `d` alone are not changed. -/
theorem gEnd_gDim (p : Poly) (P : MvPolynomial (Fin 10) ℤ) : gEnd (gDim p) P = gDim p * P := by
  induction p generalizing P with
  | nil => simp [gDim]
  | cons a p ih =>
    have h : gDim (a :: p) = C a + X 9 * gDim p := rfl
    rw [h, map_add, map_mul, LinearMap.add_apply, gEnd_C, Module.End.mul_apply, ih, gEnd_d]
    ring

/-! ### The operators of the lines -/

/-- The polynomial `Dᵢ = (ℓᵢ·k)² - 2 eᵢ (ℓᵢ·k)·p` in the scalar products. -/
noncomputable def gDen (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (i : Fin 9) :
    MvPolynomial (Fin 10) ℤ := gCv (L i) (L i) - 2 * C (e i) * gSv (L i)

theorem gInQ_symm (v w : Fin 3 → ℤ) : gInQ v w = gInQ w v := by
  have h : gDQ v w = gDQ w v := derivation_ext fun x => by
    rw [gDQ_X, gDQ_X]; congr 1
    · ext1 a; ring
    · ext1 a; ext1 b; ring
  rw [gInQ, gInQ, h, gCv_comm, mul_comm (gSv v)]

theorem gEnd_gVarS (a : Fin 3) : gEnd (gVarS a) = gInU (gBas a) := by
  rw [gVarS, gEnd_X]; fin_cases a <;> rfl

theorem gEnd_gVarC (a b : Fin 3) : gEnd (gVarC a b) = gInQ (gBas a) (gBas b) := by
  rw [gVarC, gEnd_X]
  fin_cases a <;> fin_cases b
  exacts [rfl, rfl, rfl, gInQ_symm (gBas 0) (gBas 1), rfl, rfl, gInQ_symm (gBas 0) (gBas 2),
    gInQ_symm (gBas 1) (gBas 2), rfl]

private theorem der_sum {ι : Type*} (s : Finset ι)
    (f : ι → Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ))
    (P : MvPolynomial (Fin 10) ℤ) : (∑ a ∈ s, f a) P = ∑ a ∈ s, f a P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private theorem gFst_ext {a b : MvPolynomial (Fin 10) ℤ}
    {D E : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ)} (h : a = b)
    (hX : ∀ x, D (X x) = E (X x)) : gFst a D = gFst b E := by
  rw [h, derivation_ext hX]

theorem gEnd_gSv (v : Fin 3 → ℤ) : gEnd (gSv v) = gInU v := by
  refine LinearMap.ext fun P => ?_
  have hD : gDU v = ∑ a, v a • gDU (gBas a) := derivation_ext fun x => by
    rw [gX_eq_ten]
    revert x
    refine (gTen_forall (p := fun _ y => gDU v y = (∑ a, v a • gDU (gBas a)) y)).2 ?_
    simp only [der_sum, Derivation.smul_apply, gDU_gSv, gDU_gCv,
      gDU_d, smul_zero, Finset.sum_const_zero, and_true]
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [gCv_comm, gCv_right]
      exact Finset.sum_congr rfl fun a _ => by rw [gCv_comm, C_mul']
  rw [gInU, gFst_apply, hD, gSv]
  simp only [map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply, gEnd_gVarS, gEnd_C,
    gInU, gFst_apply, gSv_bas, der_sum, Derivation.smul_apply]
  simp only [Fin.sum_univ_three, ← C_mul']; ring

theorem gEnd_gCv (v w : Fin 3 → ℤ) : gEnd (gCv v w) = gInQ v w := by
  refine LinearMap.ext fun P => ?_
  have hl : ∀ z t, gCv z t = ∑ a, C (z a) * gCv (gBas a) t := fun z t => by
    rw [gCv_comm, gCv_right]; exact Finset.sum_congr rfl fun a _ => by rw [gCv_comm]
  have hs : ∀ z, gSv z = ∑ a, C (z a) * gSv (gBas a) := fun z => by simp only [gSv_bas]; rfl
  have hD : gDQ v w = ∑ a, ∑ b, (v a * w b) • gDQ (gBas a) (gBas b) := derivation_ext fun x => by
    rw [gX_eq_ten]
    revert x
    refine (gTen_forall (p := fun _ y => gDQ v w y =
      (∑ a, ∑ b, (v a * w b) • gDQ (gBas a) (gBas b)) y)).2 ?_
    simp only [der_sum, Derivation.smul_apply, gDQ_gSv, gDQ_gCv,
      gDQ_d, smul_zero, Finset.sum_const_zero, and_true]
    rw [hs v, hs w]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hl v, hl w, Fin.sum_univ_three, ← C_mul', C_mul]; ring
  rw [gInQ, gFst_apply, hD, gCv_both v w, hs v, hs w]
  simp only [gCv_bas]
  simp only [map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply, gEnd_gVarC, gEnd_C,
    gInQ, gFst_apply, gCv_bas, der_sum, Derivation.smul_apply]
  simp only [Fin.sum_univ_three, ← C_mul', C_mul]; ring

/-- A derivation in terms of the partial derivatives. -/
private theorem der_eq_sum (D : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ))
    (P : MvPolynomial (Fin 10) ℤ) : D P = ∑ x, D (X x) * pderiv x P := by
  have h : D = ∑ x, D (X x) • pderiv x := derivation_ext fun y => by
    simp [pderiv_X, Pi.single_apply]
  conv_lhs => rw [h]
  simp

/-- **The operator of a line is the insertion of `Dᵢ`.** -/
theorem gOp_eq (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (i : Fin 9) (P : MvPolynomial (Fin 10) ℤ) :
    gOp L e i P = gEnd (gDen L e i) P := by
  have h2 : (2 * C (e i) : MvPolynomial (Fin 10) ℤ) = C (2 * e i) := by simp
  have hc : ∀ j, gLC L i j = gCv (L i) (gBas j) := fun j => by
    rw [gCv_comm, gCv_right, gLC]
    exact Finset.sum_congr rfl fun k _ => by rw [gCv_bas]
  have hcc : (∑ j, C (L i j) * gLC L i j) = gCv (L i) (L i) := by
    rw [gCv_right]; exact Finset.sum_congr rfl fun j _ => by rw [hc]
  have hs : gLS L i = gSv (L i) := rfl
  rw [gDen, h2, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, gEnd_C, gEnd_gCv,
    gEnd_gSv, gInQ, gInU, gFst_apply, gFst_apply, der_eq_sum (gDQ _ _), der_eq_sum (gDU _), gOp,
    gMul, hcc, hs, ← h2]
  simp only [gDQ_X, gDU_X, Fin.sum_univ_succ, Fin.sum_univ_zero, gDer, hc, hs, gTen]
  simp
  ring

/-- The integrand `∏ Dᵢ ^ kᵢ`. -/
noncomputable def gDenPow (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (k : Fin 9 → ℕ) :
    MvPolynomial (Fin 10) ℤ := ∏ i, gDen L e i ^ k i

theorem gOpPow_eq (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (k : Fin 9 → ℕ) :
    gOpPow L e k = gE (gDenPow L e k) := by
  have hit : ∀ (i : Fin 9) (n : ℕ) (P : MvPolynomial (Fin 10) ℤ),
      (gOp L e i)^[n] P = gEnd (gDen L e i ^ n) P := fun i n P => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, gOp_eq, pow_succ', map_mul]; rfl
  have hl : ∀ l : List (Fin 9), l.foldr (fun i g => (gOp L e i)^[k i] g) 1 =
      gE ((l.map fun i => gDen L e i ^ k i).prod) := fun l => by
    induction l with
    | nil => simp [gE_one]
    | cons i l ih => rw [List.foldr_cons, ih, hit, List.map_cons, List.prod_cons, gE_mul]
  rw [gOpPow, hl, gDenPow, ← List.ofFn_eq_map, List.prod_ofFn]

/-- The integrand of a list of labels. -/
noncomputable def gScal {ι : Type*} (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (sg : ι → ℤ)
    (kk : ι → Fin 9 → ℕ) (T : List (ι × Poly)) : MvPolynomial (Fin 10) ℤ :=
  (T.map fun t => C (sg t.1) * gDim t.2 * gDenPow L e (kk t.1)).sum

/-- **The polynomial of the operators is the Gaussian mean of the integrand.** -/
theorem gE_gScal {ι : Type*} (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (sg : ι → ℤ)
    (kk : ι → Fin 9 → ℕ) (T : List (ι × Poly)) : gE (gScal L e sg kk T) =
      (T.map fun t => C (sg t.1) * gDim t.2 * gOpPow L e (kk t.1)).sum := by
  rw [gScal, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [Function.comp_apply, mul_assoc, gE_mul, gE_mul, gEnd_C, gEnd_gDim, gOpPow_eq, mul_assoc]

end QED.ThreeLoopE.SetEGauss
