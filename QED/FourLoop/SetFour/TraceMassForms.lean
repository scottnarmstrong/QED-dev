/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceSumOne

/-!
# The scalar products without inner photon for every mass of the loop

The variables are the dimension `none`, the loop mass `some none`, the halves `x_a` of the eleven
lines and the three numerators. At the mass `1` the scalar products are those of `TraceForms`.

* `formM c`: the form with the coefficients `c`; the last two are those of `1` and of the square of
  the mass;
* `gramM`: the scalar products of the momenta; `map_gramM`: they are the functions `gramOf` of the
  variables `X_a = 2 x_a`;
* `coefSum_formM_le`, `degreeOf_formM_le`: the size and the degrees of a form.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

/-- The polynomials in the dimension, the loop mass and the fourteen variables. -/
abbrev PolyM := MvPolynomial (Option (Option (Fin 14))) ℤ

/-- The loop mass. -/
noncomputable def massM : PolyM := X (some none)

/-- The variables, the number one and the square of the mass. -/
noncomputable def mono16 (i : Fin 16) : PolyM :=
  if h : i.val < 14 then X (some (some ⟨i, h⟩)) else if i = 14 then 1 else massM ^ 2

/-- The form with the coefficients `c`. -/
noncomputable def formM : (Fin 16 → ℤ) →ₗ[ℤ] PolyM := Fintype.linearCombination ℤ mono16

theorem formM_apply (c : Fin 16 → ℤ) : formM c = ∑ i, c i • mono16 i :=
  Fintype.linearCombination_apply ..

/-- The coefficients of the scalar products of the five momenta. Only the square of the momentum of
the first line of the loop contains the mass. -/
def gramMC (a b : Fin 5) : Fin 16 → ℤ :=
  if a = 3 ∧ b = 3 then fun i => if i = 6 then 2 else if i = 15 then -1 else 0
  else fun i => if h : i.val < 15 then gramC 0 a b ⟨i, h⟩ else 0

/-- **The scalar products of the momenta.** -/
noncomputable def gramM (a b : Fin 5) : PolyM := formM (gramMC a b)

/-- The coefficients of the scalar product of two combinations of the momenta. -/
def dotMC (v w : Mom) : Fin 16 → ℤ := ∑ a, ∑ b, (v a * w b) • gramMC a b

theorem dotMom_gramM (v w : Mom) : dotMom gramM v w = formM (dotMC v w) := by
  simp only [dotMC, map_sum, map_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [zsmul_eq_mul, Int.cast_mul, gramM]

theorem dotOf_gramM (v w : Mom) : dotOf gramM v w = formM (dotMC v w) := dotMom_gramM v w

/-- The polynomials without the mass. -/
noncomputable def liftM : PolyZ →+* PolyM := (rename (Option.map some)).toRingHom

theorem liftM_X (i : Option (Fin 14)) : liftM (X i) = X (i.map some) := rename_X _ i

/-- A form without the mass. -/
theorem formM_lift (c : Fin 15 → ℤ) :
    formM (fun i => if h : i.val < 15 then c ⟨i, h⟩ else 0) = liftM (form15 c) := by
  rw [formM_apply, form15_apply, map_sum, Fin.sum_univ_castSucc]
  have h1 : ¬ (Fin.last 15).val < 15 := by decide
  rw [dite_eq_right h1, zero_smul, add_zero]
  refine sum_congr rfl fun i _ => ?_
  have h2 : (Fin.castSucc i).val < 15 := i.is_lt
  rw [dite_eq_left h2, map_zsmul]
  congr 1
  rw [mono16, mono15]
  by_cases h3 : i.val < 14
  · rw [dite_eq_left h3, dite_eq_left (show (Fin.castSucc i).val < 14 from h3), liftM_X]
    rfl
  · have h4 : Fin.castSucc i = 14 := Fin.ext (by change i.val = 14; omega)
    rw [dite_eq_right h3, dite_eq_right (show ¬ (Fin.castSucc i).val < 14 from h3),
      ite_eq_left h4, map_one]

/-- The loop mass is only in the square of the momentum of the first line. -/
theorem gramOf_mass {R : Type*} [CommRing R] [Algebra ℝ R] (M : ℝ) (x : Fin 14 → R) {a b : Fin 5}
    (h : ¬ (a = 3 ∧ b = 3)) : gramOf 0 M x a b = gramOf 0 1 x a b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd ⟨rfl, rfl⟩ h | simp [gramOf]

/-- **The scalar products are those of the contract** at the variables `X_a = 2 x_a` for the lines
and `X_a = x_a` for the numerators, for every loop mass. -/
theorem map_gramM {R : Type*} [CommRing R] [Algebra ℝ R] (φ : PolyM →+* R) (M : ℝ)
    (hM : φ massM = algebraMap ℝ R M) (a b : Fin 5) : φ (gramM a b) = gramOf 0 M
      (fun h => if h.val < 11 then 2 * φ (X (some (some h))) else φ (X (some (some h)))) a b := by
  by_cases h : a = 3 ∧ b = 3
  · obtain ⟨rfl, rfl⟩ := h
    have h1 : gramMC 3 3 = 2 • Pi.single 6 1 - Pi.single 15 1 := by decide
    have h2 (i : Fin 16) : formM (Pi.single i 1) = mono16 i := by
      rw [formM, Fintype.linearCombination_apply_single, one_smul]
    have h6 : mono16 6 = X (some (some 6)) := dite_eq_left (by decide)
    have h15 : mono16 15 = massM ^ 2 := by
      rw [mono16, dite_eq_right (by decide), ite_eq_right (by decide)]
    rw [gramM, h1, map_sub, map_nsmul, h2, h2, h6, h15, map_sub, map_nsmul, map_pow, hM, ← map_pow]
    change _ = (if (6 : Fin 14).val < 11 then _ else _) - _
    rw [ite_eq_left (by decide), nsmul_eq_mul, Nat.cast_ofNat]
  · have h1 : gramM a b = liftM (gramZ 0 a b) := by
      rw [gramM, gramMC, ite_eq_right h, formM_lift, gramZ]
    rw [gramOf_mass M _ h, h1]
    refine (map_gramZ (φ.comp liftM) 0 a b).trans ?_
    simp only [RingHom.comp_apply, liftM_X, Option.map_some]

/-! ### Sizes -/

theorem coefSum_mono16 (i : Fin 16) : coefSum (mono16 i) ≤ 1 := by
  have hs := isSize_coefSum (σ := Option (Option (Fin 14)))
  rw [mono16]
  split_ifs
  · exact (coefSum_X _).le
  · exact hs.one
  · exact (hs.pow_le (coefSum_X _).le 2).trans_eq (one_pow 2)

/-- The sum of the absolute values of the coefficients of a form. -/
def sizeM (c : Fin 16 → ℤ) : ℕ := ∑ i, (c i).natAbs

theorem coefSum_formM_le (c : Fin 16 → ℤ) : coefSum (formM c) ≤ sizeM c := by
  rw [formM_apply, sizeM, Nat.cast_sum]
  refine (isSize_coefSum.sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [zsmul_eq_mul, Nat.cast_natAbs, Int.cast_abs]
  refine (isSize_coefSum.mul _ _).trans ?_
  rw [coefSum_intCast]
  exact mul_le_of_le_one_right (abs_nonneg _) (coefSum_mono16 i)

theorem sizeM_dotMC_le (v w : Mom) :
    sizeM (dotMC v w) ≤ 8 * ((∑ a, (v a).natAbs) * ∑ b, (w b).natAbs) := by
  have h8 : ∀ a b, sizeM (gramMC a b) ≤ 8 := by decide +kernel
  have h1 (s : Finset (Fin 5)) (f : Fin 5 → Fin 16 → ℤ) :
      sizeM (∑ a ∈ s, f a) ≤ ∑ a ∈ s, sizeM (f a) := by
    simp only [sizeM]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.sum_apply]
    exact Int.natAbs_sum_le _ _
  rw [dotMC, sum_mul_sum, mul_sum]
  refine (h1 _ _).trans (sum_le_sum fun a _ => ?_)
  rw [mul_sum]
  refine (h1 _ _).trans (sum_le_sum fun b _ => ?_)
  have h2 : sizeM ((v a * w b) • gramMC a b) = (v a * w b).natAbs * sizeM (gramMC a b) := by
    simp only [sizeM, mul_sum, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
  rw [h2, Int.natAbs_mul, mul_comm]
  exact Nat.mul_le_mul_right _ (h8 a b)

/-- **The size of a scalar product is at most the product of the weights**, with the weights that
hold at the mass `1`. -/
theorem sizeM_le_weight (v w : Mom) :
    1000000 * sizeM (dotMC v w) ≤ weightN 0 v * weightN 0 w := by
  have h1 : ∀ i j, 1000000 * sizeM (dotMC (momList 0 i) (momList 0 j)) ≤
      weightT 0 i * weightT 0 j := by decide +kernel
  have h2 : ∀ i, 300 * ∑ a, (momList 0 i a).natAbs ≤ weightT 0 i := by decide +kernel
  have h3 := sizeM_dotMC_le v w
  have key (a b t : ℕ) (h : 300 * b ≤ t) : 1000000 * (8 * (a * b)) ≤ 27000 * a * t := by
    nlinarith [Nat.mul_le_mul_left (27000 * a) h, Nat.zero_le (a * b)]
  unfold weightN
  rcases look_cases 0 v with ⟨i, hi, hv⟩ | hv <;> rcases look_cases 0 w with ⟨j, hj, hw⟩ | hw <;>
    rw [hv, hw]
  · rw [← hi, ← hj]
    exact h1 i j
  · refine (Nat.mul_le_mul_left _ h3).trans ?_
    rw [mul_comm (∑ a, (v a).natAbs), mul_comm (weightT 0 i)]
    exact key _ _ _ (hi ▸ h2 i)
  · refine (Nat.mul_le_mul_left _ h3).trans ?_
    exact key _ _ _ (hj ▸ h2 j)
  · refine (Nat.mul_le_mul_left _ h3).trans (key _ _ _ ?_)
    exact Nat.mul_le_mul_right _ (by norm_num)

/-! ### Degrees -/

/-- The degree of a form in the mass (`none`) or in one of the fourteen variables is at most this
number. -/
def degM (j : Option (Fin 14)) (c : Fin 16 → ℤ) : ℕ :=
  j.elim (if c 15 = 0 then 0 else 2) fun j => if c (Fin.castLE (by norm_num) j) = 0 then 0 else 1

theorem degreeOf_formM_le (j : Option (Fin 14)) (c : Fin 16 → ℤ) :
    degreeOf (some j) (formM c) ≤ degM j c := by
  rw [formM_apply]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
  by_cases h3 : c i = 0
  · rw [h3, zero_smul, degreeOf_zero]
    exact Nat.zero_le _
  rw [zsmul_eq_mul]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_intCast, zero_add, mono16]
  split_ifs with hi h14
  · by_cases hj : j = some ⟨i, hi⟩
    · subst hj
      have h2 : c (Fin.castLE (by norm_num) (⟨i, hi⟩ : Fin 14)) ≠ 0 := h3
      rw [degreeOf_X_self, degM, Option.elim_some, ite_eq_right h2]
    · rw [degreeOf_X_of_ne fun h => hj (Option.some.inj h)]
      exact Nat.zero_le _
  · rw [← C_1, degreeOf_C]
    exact Nat.zero_le _
  · have h15 : i = 15 := by
      have h1 := i.is_lt
      have h2 : i.val ≠ 14 := fun h => h14 (Fin.ext h)
      exact Fin.ext (by change i.val = 15; omega)
    subst h15
    rcases j with _ | j
    · rw [massM, degreeOf_X_self_pow, degM, Option.elim_none, ite_eq_right h3]
    · rw [massM, degreeOf_X_pow_of_ne _ (by simp)]
      exact Nat.zero_le _

theorem degreeOf_none_formM (c : Fin 16 → ℤ) : degreeOf none (formM c) = 0 := by
  rw [formM_apply]
  refine Nat.le_zero.mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_))
  rw [zsmul_eq_mul]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_intCast, zero_add, mono16]
  split_ifs
  · rw [degreeOf_X_of_ne (by simp)]
  · rw [← C_1, degreeOf_C]
  · rw [massM, degreeOf_X_pow_of_ne _ (by simp)]

end QED.FourLoop.TraceModel

end
