/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceSize
public import QED.FourLoop.LoopB.LinkForms
public import QED.FourLoop.SetFour.TraceWords

/-!
# The scalar products of group IV(b) as linear forms with integer coefficients

The variables are the dimension `none`, the halves `x_a` of the eleven lines, `a < 11`, and the
three numerators `11`, `12`, `13`. The loop mass is `1`.

* `form15 c`: the linear form with the coefficients `c`; the last coefficient is the one of `1`;
* `gramC`, `gramZ`: the scalar products of the momenta; `map_gramZ`: they are the functions
  `gramOf` of the variables `X_a = 2 x_a`;
* `coefSum_form15_le`, `degreeOf_form15_le`: the size and the degrees of a linear form.
-/

@[expose] public section

open Finset MvPolynomial
open QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link

namespace QED.FourLoop.TraceModel

/-- The polynomials in the dimension and the fourteen variables. -/
abbrev PolyZ := MvPolynomial (Option (Fin 14)) ℤ

/-- The variables and the number one. -/
noncomputable def mono15 (i : Fin 15) : PolyZ := if h : i.val < 14 then X (some ⟨i, h⟩) else 1

/-- The linear form with the coefficients `c`. -/
noncomputable def form15 : (Fin 15 → ℤ) →ₗ[ℤ] PolyZ := Fintype.linearCombination ℤ mono15

theorem form15_apply (c : Fin 15 → ℤ) : form15 c = ∑ i, c i • mono15 i :=
  Fintype.linearCombination_apply ..

/-- The form of the variable number `i`. -/
def unitC (i : Fin 15) : Fin 15 → ℤ := fun j => if j = i then 1 else 0

/-- The coefficients of the scalar products of the five momenta. -/
def gramC (E : Fin 3) (a b : Fin 5) : Fin 15 → ℤ :=
  let u := unitC
  let k03 := u 0 + u 6 - (if E = 1 then u 7 else u 9)
  let k13 := u 2 + u 6 - u 10
  let k23 := if E = 1 then u 0 + u 3 + u 6 - u 8 + u 13 - k03 else u 3 + u 6 - u 7
  let k02 := if E = 1 then u 13 else u 8 - u 0 - u 3 - u 6 + k03 + k23
  let k12 := if E = 1 then u 9 - u 2 - u 3 - u 6 + k13 + k23 else u 13
  let k01 := u 0 + u 2 - u 1
  let k0p := u 4 - u 0
  let k1p := u 5 - u 2
  (![![u 0 + u 0, k01, k02, k03, k0p], ![k01, u 2 + u 2, k12, k13, k1p],
    ![k02, k12, u 3 + u 3, k23, u 11], ![k03, k13, k23, u 6 + u 6 - u 14, u 12],
    ![k0p, k1p, u 11, u 12, -u 14]] : Fin 5 → Fin 5 → Fin 15 → ℤ) a b

/-- **The scalar products of the momenta.** -/
noncomputable def gramZ (E : Fin 3) (a b : Fin 5) : PolyZ := form15 (gramC E a b)

theorem form15_unit (i : Fin 15) : form15 (unitC i) = mono15 i := by
  rw [form15_apply, Finset.sum_eq_single i]
  · rw [unitC, ite_eq_left rfl, one_smul]
  · exact fun j _ hj => by rw [unitC, ite_eq_right hj, zero_smul]
  · exact fun h => absurd (mem_univ i) h

private theorem map_gramZ_one {R : Type*} [CommRing R] [Algebra ℝ R] (φ : PolyZ →+* R) {E : Fin 3}
    (hE : E = 1) (hh : ∀ y : R, algebraMap ℝ R (1 / 2) * (2 * y) = y) (a b : Fin 5) :
    φ (gramZ E a b) = gramOf E 1
      (fun h => if h.val < 11 then 2 * φ (X (some h)) else φ (X (some h))) a b := by
  have h1 : φ (mono15 14) = 1 := map_one φ
  have h2 (i : Fin 14) : φ (mono15 i.castSucc) = φ (X (some i)) :=
    congrArg φ (dite_eq_left i.is_lt)
  have e0 := h2 0
  have e1 := h2 1
  have e2 := h2 2
  have e3 := h2 3
  have e4 := h2 4
  have e5 := h2 5
  have e6 := h2 6
  have e7 := h2 7
  have e8 := h2 8
  have e9 := h2 9
  have e10 := h2 10
  have e11 := h2 11
  have e12 := h2 12
  have e13 := h2 13
  simp only [Fin.reduceCastSucc] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  unfold gramOf
  generalize algebraMap ℝ R (1 / 2) = q at *
  fin_cases a <;> fin_cases b <;>
    simp [gramZ, gramC, hE, map_add, map_sub, form15_unit, mul_add, mul_sub, hh, h1, e0, e1, e2,
      e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] <;> ring

private theorem map_gramZ_ne {R : Type*} [CommRing R] [Algebra ℝ R] (φ : PolyZ →+* R) {E : Fin 3}
    (hE : E ≠ 1) (hh : ∀ y : R, algebraMap ℝ R (1 / 2) * (2 * y) = y) (a b : Fin 5) :
    φ (gramZ E a b) = gramOf E 1
      (fun h => if h.val < 11 then 2 * φ (X (some h)) else φ (X (some h))) a b := by
  have h1 : φ (mono15 14) = 1 := map_one φ
  have h2 (i : Fin 14) : φ (mono15 i.castSucc) = φ (X (some i)) :=
    congrArg φ (dite_eq_left i.is_lt)
  have e0 := h2 0
  have e1 := h2 1
  have e2 := h2 2
  have e3 := h2 3
  have e4 := h2 4
  have e5 := h2 5
  have e6 := h2 6
  have e7 := h2 7
  have e8 := h2 8
  have e9 := h2 9
  have e10 := h2 10
  have e11 := h2 11
  have e12 := h2 12
  have e13 := h2 13
  simp only [Fin.reduceCastSucc] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  unfold gramOf
  generalize algebraMap ℝ R (1 / 2) = q at *
  fin_cases a <;> fin_cases b <;>
    simp [gramZ, gramC, hE, map_add, map_sub, form15_unit, mul_add, mul_sub, hh, h1, e0, e1, e2,
      e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] <;> ring

/-- **The scalar products are those of the contract** at the variables `X_a = 2 x_a` for the lines
and `X_a = x_a` for the numerators, at the loop mass `1`. -/
theorem map_gramZ {R : Type*} [CommRing R] [Algebra ℝ R] (φ : PolyZ →+* R) (E : Fin 3)
    (a b : Fin 5) : φ (gramZ E a b) = gramOf E 1
      (fun h => if h.val < 11 then 2 * φ (X (some h)) else φ (X (some h))) a b := by
  have hh (y : R) : algebraMap ℝ R (1 / 2) * (2 * y) = y := by
    rw [← mul_assoc, ← map_ofNat (algebraMap ℝ R) 2, ← map_mul]
    norm_num
  by_cases hE : E = 1
  · exact map_gramZ_one φ hE hh a b
  · exact map_gramZ_ne φ hE hh a b

/-- The coefficients of the scalar product of two combinations of the momenta. -/
def dotC (E : Fin 3) (v w : Mom) : Fin 15 → ℤ := ∑ a, ∑ b, (v a * w b) • gramC E a b

theorem dotMom_gramZ (E : Fin 3) (v w : Mom) : dotMom (gramZ E) v w = form15 (dotC E v w) := by
  simp only [dotC, map_sum, map_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [zsmul_eq_mul, Int.cast_mul, gramZ]

theorem dotOf_gramZ (E : Fin 3) (v w : Mom) : dotOf (gramZ E) v w = form15 (dotC E v w) :=
  dotMom_gramZ E v w

/-! ### Sizes -/

theorem coefSum_intCast {σ : Type*} (n : ℤ) : coefSum (n : MvPolynomial σ ℤ) = |(n : ℝ)| := by
  rw [show (n : MvPolynomial σ ℤ) = monomial 0 n from (eq_intCast C n).symm]
  exact coefSum_monomial 0 n

theorem coefSum_mono15 (i : Fin 15) : coefSum (mono15 i) ≤ 1 := by
  rw [mono15]
  split_ifs
  · exact (coefSum_X _).le
  · exact isSize_coefSum.one

theorem _root_.QED.DimReg.FormalTrace.IsSize.sum {R ι : Type*} [CommRing R]
    {N : R → ℝ} (h : IsSize N) (s : Finset ι) (f : ι → R) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h.add _ _).trans (by linarith)

/-- The sum of the absolute values of the coefficients of a form. -/
def sizeC (c : Fin 15 → ℤ) : ℕ := ∑ i, (c i).natAbs

theorem coefSum_form15_le (c : Fin 15 → ℤ) : coefSum (form15 c) ≤ sizeC c := by
  rw [form15_apply, sizeC, Nat.cast_sum]
  refine (isSize_coefSum.sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [zsmul_eq_mul, Nat.cast_natAbs, Int.cast_abs]
  refine (isSize_coefSum.mul _ _).trans ?_
  rw [coefSum_intCast]
  exact mul_le_of_le_one_right (abs_nonneg _) (coefSum_mono15 i)

theorem sizeC_dotC_le (E : Fin 3) (v w : Mom) :
    sizeC (dotC E v w) ≤ 8 * ((∑ a, (v a).natAbs) * ∑ b, (w b).natAbs) := by
  have h8 : ∀ E a b, sizeC (gramC E a b) ≤ 8 := by decide +kernel
  have h1 (s : Finset (Fin 5)) (f : Fin 5 → Fin 15 → ℤ) :
      sizeC (∑ a ∈ s, f a) ≤ ∑ a ∈ s, sizeC (f a) := by
    simp only [sizeC]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.sum_apply]
    exact Int.natAbs_sum_le _ _
  rw [dotC, sum_mul_sum, mul_sum]
  refine (h1 _ _).trans (sum_le_sum fun a _ => ?_)
  rw [mul_sum]
  refine (h1 _ _).trans (sum_le_sum fun b _ => ?_)
  have h2 : sizeC ((v a * w b) • gramC E a b) = (v a * w b).natAbs * sizeC (gramC E a b) := by
    simp only [sizeC, mul_sum, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
  rw [h2, Int.natAbs_mul, mul_comm]
  exact Nat.mul_le_mul_right _ (h8 E a b)

/-! ### Degrees -/

theorem degreeOf_intCast {σ : Type*} (i : σ) (n : ℤ) : degreeOf i (n : MvPolynomial σ ℤ) = 0 := by
  rw [show (n : MvPolynomial σ ℤ) = C n from (eq_intCast C n).symm]
  exact degreeOf_C n i

/-- The degree of a form in a variable is at most `1`, and `0` if the coefficient is zero. -/
def degC (j : Fin 14) (c : Fin 15 → ℤ) : ℕ := if c j.castSucc = 0 then 0 else 1

theorem degreeOf_form15_le (j : Fin 14) (c : Fin 15 → ℤ) :
    degreeOf (some j) (form15 c) ≤ degC j c := by
  rw [form15_apply]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
  by_cases h3 : c i = 0
  · rw [h3, zero_smul, degreeOf_zero]
    exact Nat.zero_le _
  rw [zsmul_eq_mul]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_intCast, zero_add]
  by_cases hi : i.val < 14
  · rw [mono15, dite_eq_left hi]
    by_cases hj : j = ⟨i, hi⟩
    · have h2 : j.castSucc = i := by rw [hj]; rfl
      rw [degC, h2, ite_eq_right h3, hj, degreeOf_X_self]
    · rw [degreeOf_X_of_ne fun h => hj (Option.some.inj h)]
      exact Nat.zero_le _
  · rw [mono15, dite_eq_right hi, ← C_1, degreeOf_C]
    exact Nat.zero_le _

theorem degreeOf_none_form15 (c : Fin 15 → ℤ) : degreeOf none (form15 c) = 0 := by
  rw [form15_apply]
  refine Nat.le_zero.mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_))
  rw [zsmul_eq_mul]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_intCast, zero_add, mono15]
  split_ifs
  · rw [degreeOf_X_of_ne (by simp)]
  · rw [← C_1, degreeOf_C]

end QED.FourLoop.TraceModel

end
