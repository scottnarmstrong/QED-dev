/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jLiftDeriv
public import QED.Algebra.IBPCertPoly
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Insertions into a three-loop Gaussian integral as operators on polynomials

This file is independent of the family. The data are the loop momenta `ℓᵢ = Σₐ L i a • kₐ` of nine
denominators and the coefficients `e i` of the external momentum, `Dᵢ = ℓᵢ² - 2 eᵢ ℓᵢ·p` with
`p² = -1`. The Gaussian integral of `exp (-Σ βᵢ Dᵢ)` over three loop momenta in dimension `d` is
`π ^ (3 d / 2)` times `gGauss L e d β = U ^ (-d / 2) exp (-F / U)`, and the insertion of `Dᵢ` is
`gIns i = -∂ᵢ`.

On `gGauss` times a polynomial in the means `s_j`, the half covariances `c_jk` and `d`, evaluated at
`gPt`, the insertion of `Dᵢ` acts as the first-order operator `gOp L e i`. Hence every product of
insertions is given by a polynomial (`gInsPow_gGauss`), for every complex `d`, and so is every sum
over labels (`gLift_eq`). The proof is by induction over the insertions; nothing is expanded.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEGauss

open MvPolynomial QED.Algebra.IBPCert

variable (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ)

/-! ### The Gaussian integral -/

/-- The matrix of the quadratic form `Σ βᵢ ℓᵢ²`. -/
def gMat (β : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => ∑ i, β i * ((L i a : ℝ) * L i b)

/-- The vector of the linear form `Σ βᵢ eᵢ ℓᵢ`. -/
def gVec (β : Fin 9 → ℝ) : Fin 3 → ℝ := fun a => ∑ i, β i * ((e i : ℝ) * L i a)

/-- The first Symanzik polynomial with all nine denominators. -/
def gU (β : Fin 9 → ℝ) : ℝ := (gMat L β).det

/-- The on-shell second Symanzik polynomial with all nine denominators. -/
def gF (β : Fin 9 → ℝ) : ℝ := gVec L e β ⬝ᵥ (gMat L β).adjugate.mulVec (gVec L e β)

/-- The Gaussian integral of `exp (-Σ βᵢ Dᵢ)`, without its power of `π`. -/
noncomputable def gGauss (d : ℂ) (β : Fin 9 → ℝ) : ℂ :=
  (gU L β : ℂ) ^ (-d / 2) * (Real.exp (-(gF L e β / gU L β)) : ℂ)

/-- Minus the partial derivative in the parameter `i`: the insertion of `Dᵢ`. -/
noncomputable def gIns (i : Fin 9) (f : (Fin 9 → ℝ) → ℂ) : (Fin 9 → ℝ) → ℂ :=
  fun β => -deriv (fun t => f (Function.update β i t)) (β i)

/-- The insertion of `∏ Dᵢ ^ kᵢ`. -/
noncomputable def gInsPow (k : Fin 9 → ℕ) (f : (Fin 9 → ℝ) → ℂ) : (Fin 9 → ℝ) → ℂ :=
  (List.finRange 9).foldr (fun i g => (gIns i)^[k i] g) f

/-- The coefficient of the external momentum in the mean of `k_j`. -/
noncomputable def gS (β : Fin 9 → ℝ) (j : Fin 3) : ℝ :=
  (gMat L β).adjugate.mulVec (gVec L e β) j / gU L β

/-- Half the entry `(j, k)` of the inverse of `gMat`. -/
noncomputable def gC (β : Fin 9 → ℝ) (j k : Fin 3) : ℝ :=
  (gMat L β).adjugate j k / (2 * gU L β)

/-- The values of the ten variables `s₁, s₂, s₃, c₁₁, c₁₂, c₁₃, c₂₂, c₂₃, c₃₃, d`. -/
noncomputable def gPt (d : ℂ) (β : Fin 9 → ℝ) : Fin 10 → ℂ :=
  ![(gS L e β 0 : ℂ), (gS L e β 1 : ℂ), (gS L e β 2 : ℂ), (gC L β 0 0 : ℂ), (gC L β 0 1 : ℂ),
    (gC L β 0 2 : ℂ), (gC L β 1 1 : ℂ), (gC L β 1 2 : ℂ), (gC L β 2 2 : ℂ), d]

/-! ### The operators -/

/-- The variable `s_j`. -/
noncomputable def gVarS (j : Fin 3) : MvPolynomial (Fin 10) ℤ := X (![0, 1, 2] j)

/-- The variable `c_jk`. -/
noncomputable def gVarC (j k : Fin 3) : MvPolynomial (Fin 10) ℤ :=
  X ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin 10) j k)

/-- The mean `s·ℓᵢ` of the momentum of a line. -/
noncomputable def gLS (i : Fin 9) : MvPolynomial (Fin 10) ℤ := ∑ j, C (L i j) * gVarS j

/-- The covariance `c_j·ℓᵢ`. -/
noncomputable def gLC (i : Fin 9) (j : Fin 3) : MvPolynomial (Fin 10) ℤ :=
  ∑ k, C (L i k) * gVarC j k

/-- The mean of `Dᵢ`. -/
noncomputable def gMul (i : Fin 9) : MvPolynomial (Fin 10) ℤ :=
  X 9 * (∑ j, C (L i j) * gLC L i j) - gLS L i ^ 2 + 2 * C (e i) * gLS L i

/-- The derivatives in the parameter `i` of the nine variables `s_j`, `c_jk` (and `0` for `d`). -/
noncomputable def gDer (i : Fin 9) : Fin 10 → MvPolynomial (Fin 10) ℤ :=
  ![2 * gLC L i 0 * (C (e i) - gLS L i), 2 * gLC L i 1 * (C (e i) - gLS L i),
    2 * gLC L i 2 * (C (e i) - gLS L i), -2 * gLC L i 0 * gLC L i 0, -2 * gLC L i 0 * gLC L i 1,
    -2 * gLC L i 0 * gLC L i 2, -2 * gLC L i 1 * gLC L i 1, -2 * gLC L i 1 * gLC L i 2,
    -2 * gLC L i 2 * gLC L i 2, 0]

/-- The insertion of `Dᵢ`, on the polynomial factor of the Gaussian integral. -/
noncomputable def gOp (i : Fin 9) (P : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  gMul L e i * P - ∑ x, gDer L e i x * pderiv x P

/-- The insertion of `∏ Dᵢ ^ kᵢ`, applied to `1`. -/
noncomputable def gOpPow (k : Fin 9 → ℕ) : MvPolynomial (Fin 10) ℤ :=
  (List.finRange 9).foldr (fun i g => (gOp L e i)^[k i] g) 1

/-- An integer polynomial in the dimension, as a polynomial in the tenth variable. -/
noncomputable def gDim (p : Poly) : MvPolynomial (Fin 10) ℤ := p.foldr (fun a q => C a + X 9 * q) 0

/-! ### Comparison with the two forms -/

/-- The integer line data as real vectors. -/
def gLineR (i : Fin 9) : Fin 3 → ℝ := fun a => L i a

variable {L e}

theorem gU_eq (β : Fin 9 → ℝ) : gU L β = SetEF3j.jDet fun a b => gMat L β a b := by
  have h : ∀ a b, gMat L β a b = gMat L β b a := fun a b => by
    simp only [gMat, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [gU, Matrix.det_fin_three, SetEF3j.jDet, SetEF3j.jAdj, Matrix.cons_val]
  rw [h 1 0, h 2 0, h 2 1]; ring

private theorem adj_eq (β : Fin 9 → ℝ) (j k : Fin 3) : (gMat L β).adjugate j k =
    SetEF3j.jAdj (fun a b => gMat L β a b)
      ((![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]] : Fin 3 → Fin 3 → Fin 6) j k) := by
  have h : ∀ a b, gMat L β a b = gMat L β b a := fun a b => by
    simp only [gMat, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 := h 1 0; have h2 := h 2 0; have h3 := h 2 1
  rw [Matrix.adjugate_fin_three]
  fin_cases j <;> fin_cases k <;> simp [SetEF3j.jAdj, h1, h2, h3] <;> ring

private theorem num_eq (β : Fin 9 → ℝ) (j : Fin 3) :
    (gMat L β).adjugate.mulVec (gVec L e β) j =
      SetEF3j.jNum (fun a b => gMat L β a b) (gVec L e β) j := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adj_eq]
  fin_cases j <;> simp [SetEF3j.jNum]

theorem gGauss_eq (d : ℂ) (β : Fin 9 → ℝ) :
    gGauss L e d β = SetEF3j.jG d (fun a b => gMat L β a b) (gVec L e β) := by
  simp only [gGauss, SetEF3j.jG, gF, dotProduct, num_eq, gU_eq]

/-- The state of `QED.ThreeLoopE.SetEF3j.jSt` at a parameter point. -/
noncomputable def gX (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (β : Fin 9 → ℝ) : Fin 9 → ℝ :=
  SetEF3j.jSt (fun a b => gMat L β a b) (gVec L e β)

/-- The variables in terms of the state. -/
theorem gPt_eq (d : ℂ) (β : Fin 9 → ℝ) : gPt L e d β =
    ![((1 - gX L e β 0 : ℝ) : ℂ), ((1 - gX L e β 1 : ℝ) : ℂ), ((1 - gX L e β 2 : ℝ) : ℂ),
      (gX L e β 3 : ℂ), (gX L e β 4 : ℂ), (gX L e β 5 : ℂ), (gX L e β 6 : ℂ), (gX L e β 7 : ℂ),
      (gX L e β 8 : ℂ), d] := by
  ext x
  fin_cases x <;> simp [gPt, gS, gC, gX, SetEF3j.jSt, num_eq, adj_eq, gU_eq]

/-! ### Derivatives -/

theorem hasDerivAt_gX (β : Fin 9 → ℝ) (i : Fin 9) (h0 : gU L β ≠ 0) (s : Fin 9) :
    HasDerivAt (fun u => gX L e (Function.update β i u) s)
      (SetEF3j.jDst (gLineR L i) (e i) (gX L e β) s) (β i) := by
  have h := SetEF3j.hasDerivAt_jSt (q := fun u a b => gMat L (Function.update β i u) a b)
    (b := fun u => gVec L e (Function.update β i u)) (v := gLineR L i) (e := e i) (t := β i)
    (fun a b => SetEF3j.hasDerivAt_update_sum β i fun i => (L i a : ℝ) * L i b)
    (fun a => SetEF3j.hasDerivAt_update_sum β i fun i => (e i : ℝ) * L i a)
  simp only [Function.update_eq_self, ← gU_eq] at h
  exact h h0 s

theorem hasDerivAt_gGauss (d : ℂ) (β : Fin 9 → ℝ) (i : Fin 9) (h0 : 0 < gU L β) :
    HasDerivAt (fun u => gGauss L e d (Function.update β i u)) (-(gGauss L e d β *
      (d * SetEF3j.jMA (gLineR L i) (gX L e β) +
        SetEF3j.jMB (gLineR L i) (e i) (gX L e β) : ℂ))) (β i) := by
  have h := SetEF3j.hasDerivAt_jG (q := fun u a b => gMat L (Function.update β i u) a b)
    (b := fun u => gVec L e (Function.update β i u)) (v := gLineR L i) (e := e i) (t := β i)
    (fun a b => SetEF3j.hasDerivAt_update_sum β i fun i => (L i a : ℝ) * L i b)
    (fun a => SetEF3j.hasDerivAt_update_sum β i fun i => (e i : ℝ) * L i a) d
  simp only [Function.update_eq_self, ← gU_eq] at h
  simp only [gGauss_eq]
  exact h h0

theorem aeval_gMul (d : ℂ) (β : Fin 9 → ℝ) (i : Fin 9) : aeval (gPt L e d β) (gMul L e i) =
    d * SetEF3j.jMA (gLineR L i) (gX L e β) + SetEF3j.jMB (gLineR L i) (e i) (gX L e β) := by
  rw [gPt_eq]
  simp [gMul, gLC, gLS, gVarC, gVarS, Fin.sum_univ_three, SetEF3j.jMA, SetEF3j.jMB,
    SetEF3j.jCv, SetEF3j.jEv, gLineR]
  ring

/-- The derivatives of the variables are the values of `gDer`. -/
theorem hasDerivAt_gPt (d : ℂ) (β : Fin 9 → ℝ) (i : Fin 9) (h0 : gU L β ≠ 0) (x : Fin 10) :
    HasDerivAt (fun u => gPt L e d (Function.update β i u) x)
      (aeval (gPt L e d β) (gDer L e i x)) (β i) := by
  have h := hasDerivAt_gX (e := e) β i h0
  simp only [gPt_eq]
  fin_cases x
  · refine ((h 0).const_sub 1).ofReal_comp.congr_deriv ?_
    simp [gDer, gLC, gLS, gVarC, gVarS, Fin.sum_univ_three, SetEF3j.jDst, SetEF3j.jCv,
      SetEF3j.jEv, gLineR]; ring
  · refine ((h 1).const_sub 1).ofReal_comp.congr_deriv ?_
    simp [gDer, gLC, gLS, gVarC, gVarS, Fin.sum_univ_three, SetEF3j.jDst, SetEF3j.jCv,
      SetEF3j.jEv, gLineR]; ring
  · refine ((h 2).const_sub 1).ofReal_comp.congr_deriv ?_
    simp [gDer, gLC, gLS, gVarC, gVarS, Fin.sum_univ_three, SetEF3j.jDst, SetEF3j.jCv,
      SetEF3j.jEv, gLineR]; ring
  · refine (h 3).ofReal_comp.congr_deriv ?_
    simp [gDer, gLC, gVarC, Fin.sum_univ_three, SetEF3j.jDst, SetEF3j.jCv, gLineR]
  · refine (h 4).ofReal_comp.congr_deriv ?_
    simp [gDer, gLC, gVarC, Fin.sum_univ_three, SetEF3j.jDst, SetEF3j.jCv, gLineR]
  · refine (h 5).ofReal_comp.congr_deriv ?_
    simp [gDer, gLC, gVarC, Fin.sum_univ_three, SetEF3j.jDst, SetEF3j.jCv, gLineR]
  · refine (h 6).ofReal_comp.congr_deriv ?_
    simp [gDer, gLC, gVarC, Fin.sum_univ_three, SetEF3j.jDst, SetEF3j.jCv, gLineR]
  · refine (h 7).ofReal_comp.congr_deriv ?_
    simp [gDer, gLC, gVarC, Fin.sum_univ_three, SetEF3j.jDst, SetEF3j.jCv, gLineR]
  · refine (h 8).ofReal_comp.congr_deriv ?_
    simp [gDer, gLC, gVarC, Fin.sum_univ_three, SetEF3j.jDst, SetEF3j.jCv, gLineR]
  · simpa [gDer] using hasDerivAt_const (β i) d

/-- The chain rule for a polynomial along a differentiable curve. -/
theorem hasDerivAt_aeval {y : ℝ → Fin 10 → ℂ} {y' : Fin 10 → ℂ} {t : ℝ}
    (hy : ∀ x, HasDerivAt (fun u => y u x) (y' x) t) (P : MvPolynomial (Fin 10) ℤ) :
    HasDerivAt (fun u => aeval (y u) P) (∑ x, y' x * aeval (y t) (pderiv x P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t (a : ℂ)
  | add P Q hP hQ =>
    simp only [map_add]
    refine (hP.fun_add hQ).congr_deriv ?_
    simp only [mul_add, Finset.sum_add_distrib]
  | mul_X P j hP =>
    simp only [map_mul, aeval_X]
    refine (hP.fun_mul (hy j)).congr_deriv ?_
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, aeval_X, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by ring
    · rw [Finset.sum_eq_single j]
      · simp; ring
      · intro x _ hx
        simp [Pi.single_eq_of_ne' hx]
      · simp

theorem continuous_gU : Continuous (gU L) := by
  have h : ∀ a b, Continuous fun β => gMat L β a b := fun a b => by
    simp only [gMat, Matrix.of_apply]; fun_prop
  simp only [funext (gU_eq (L := L)), SetEF3j.jDet, SetEF3j.jAdj, Matrix.cons_val]
  fun_prop

theorem eventually_gU_pos (β : Fin 9 → ℝ) (i : Fin 9) (h0 : 0 < gU L β) :
    ∀ᶠ u in nhds (β i), 0 < gU L (Function.update β i u) := by
  have h : Continuous fun u => gU L (Function.update β i u) :=
    continuous_gU.comp (continuous_const.update i continuous_id)
  exact h.continuousAt.eventually (lt_mem_nhds (by simpa using h0))

/-! ### Insertions are operators -/

variable (L e) in
/-- `f` is the Gaussian integral times the value of the polynomial `P`, where `U > 0`. -/
def GRep (d : ℂ) (f : (Fin 9 → ℝ) → ℂ) (P : MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ β, 0 < gU L β → f β = gGauss L e d β * aeval (gPt L e d β) P

theorem GRep.one (d : ℂ) : GRep L e d (gGauss L e d) 1 := fun β _ => by simp

/-- **One insertion of `Dᵢ` is the operator `gOp i`.** -/
theorem GRep.ins {d : ℂ} {f : (Fin 9 → ℝ) → ℂ} {P : MvPolynomial (Fin 10) ℤ}
    (h : GRep L e d f P) (i : Fin 9) : GRep L e d (gIns i f) (gOp L e i P) := by
  intro β hβ
  have h1 := (hasDerivAt_gGauss (e := e) d β i hβ).fun_mul
    (hasDerivAt_aeval (hasDerivAt_gPt (e := e) d β i hβ.ne') P)
  have h2 := h1.congr_of_eventuallyEq
    ((eventually_gU_pos β i hβ).mono fun u hu => h (Function.update β i u) hu)
  simp only [gIns, h2.deriv, Function.update_eq_self, gOp, map_sub, map_mul, map_sum, aeval_gMul]
  ring

theorem GRep.iter {d : ℂ} {f : (Fin 9 → ℝ) → ℂ} {P : MvPolynomial (Fin 10) ℤ}
    (h : GRep L e d f P) (i : Fin 9) (k : ℕ) :
    GRep L e d ((gIns i)^[k] f) ((gOp L e i)^[k] P) := by
  induction k with
  | zero => exact h
  | succ k ih => simp only [Function.iterate_succ_apply']; exact ih.ins i

/-- **A product of insertions is the Gaussian integral times the polynomial `gOpPow`.** -/
theorem gInsPow_gGauss (d : ℂ) (k : Fin 9 → ℕ) :
    GRep L e d (gInsPow k (gGauss L e d)) (gOpPow L e k) := by
  unfold gInsPow gOpPow
  induction List.finRange 9 with
  | nil => exact GRep.one d
  | cons i l ih => exact ih.iter i (k i)

theorem gGauss_ne_zero {β : Fin 9 → ℝ} (d : ℂ) (h0 : 0 < gU L β) : gGauss L e d β ≠ 0 := by
  refine mul_ne_zero ?_ (by exact_mod_cast (Real.exp_pos _).ne')
  simp [Complex.cpow_eq_zero_iff, h0.ne']

theorem aeval_gDim (y : Fin 10 → ℂ) (p : Poly) : aeval y (gDim p) = Poly.eval (y 9) p := by
  induction p with
  | nil => simp [gDim]
  | cons a p ih =>
    have h : gDim (a :: p) = C a + X 9 * gDim p := rfl
    simp [h, ih, Poly.eval_cons]

/-- **The Gaussian mean of a combination of labels**, each lifted to the powers `pw t` with the sign
`sg t`, is the value of one polynomial, for every complex dimension. -/
theorem gLift_eq (d : ℂ) {β : Fin 9 → ℝ} (h0 : 0 < gU L β) (sg : List ℤ → ℤ)
    (pw : List ℤ → Fin 9 → ℕ) (T : LinComb) :
    (T.map fun t => Poly.eval d t.2 * (sg t.1 : ℂ) *
      (gInsPow (pw t.1) (gGauss L e d) β / gGauss L e d β)).sum =
    aeval (gPt L e d β) (T.map fun t => C (sg t.1) * gDim t.2 * gOpPow L e (pw t.1)).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    have h9 : gPt L e d β 9 = d := rfl
    have hc : aeval (gPt L e d β) (C (sg t.1) : MvPolynomial (Fin 10) ℤ) = (sg t.1 : ℂ) := by simp
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, map_add,
      gInsPow_gGauss d (pw t.1) β h0, mul_div_cancel_left₀ _ (gGauss_ne_zero d h0), map_mul,
      map_mul, aeval_gDim, h9, hc]
    ring

end QED.ThreeLoopE.SetEGauss
