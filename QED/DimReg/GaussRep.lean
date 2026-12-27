/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussForm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The derivatives of the integral over the loop momenta

Let `U` be the determinant of the loop block of the quadratic form and `V` the determinant of the
whole form, as polynomials in the `K` variables. Then
`gauss d s y = U ^ (-d / 2) exp (-m · y - s V / U)`.

* `DegLe i J a q`: the monomials of `q` have degree at most `a - J` in the variable `i`;
* `rep l`: the sum of the terms `q U ^ (-d / 2 - a) exp (-m · y - s V / U)` for `(q, a)` in `l`;
* `exists_rep`: where `U > 0`, each iterated derivative of `gauss` is such a sum. If the variable
  `i` belongs to a line, then `DegLe i J a q` holds with `J` the number of derivatives in the
  variable `i` if the constant `m i` is `0`, and with `J = 0` otherwise.
-/

@[expose] public section

open Matrix Set MvPolynomial QED.DimReg.F3cJet

namespace QED.DimReg

/-! ### Degrees in one variable -/

/-- The monomials of `q` have degree at most `a - J` in the variable `i`. -/
def DegLe {K : ℕ} (i : Fin K) (J a : ℕ) (q : MvPolynomial (Fin K) ℝ) : Prop :=
  ∀ α ∈ q.support, α i + J ≤ a

namespace DegLe

variable {K : ℕ} {i : Fin K} {J J' a a' : ℕ} {p q : MvPolynomial (Fin K) ℝ}

theorem zero : DegLe i J a (0 : MvPolynomial (Fin K) ℝ) := by simp [DegLe]

theorem const (c : ℝ) : DegLe i 0 a (C c : MvPolynomial (Fin K) ℝ) := by
  classical
  intro α hα
  rw [mem_support_iff, coeff_C] at hα
  split_ifs at hα with h
  · subst h; simp
  · exact absurd rfl hα

theorem mono (h : DegLe i J a q) (hJ : J' ≤ J) (ha : a ≤ a') : DegLe i J' a' q := fun α hα => by
  have := h α hα; omega

theorem add (h : DegLe i J a p) (h' : DegLe i J a q) : DegLe i J a (p + q) := by
  classical
  exact fun α hα => (Finset.mem_union.1 (support_add hα)).elim (h α) (h' α)

theorem mul (h : DegLe i J a p) (h' : DegLe i J' a' q) : DegLe i (J + J') (a + a') (p * q) := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (support_mul p q hα)
  have h1 := h β hβ
  have h2 := h' γ hγ
  simp only [Finsupp.add_apply]
  omega

theorem const_mul (c : ℝ) (h : DegLe i J a q) : DegLe i J a (C c * q) := by
  simpa using (const (i := i) (a := 0) c).mul h

theorem neg (h : DegLe i J a q) : DegLe i J a (-q) := by
  simpa using h.const_mul (-1)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial (Fin K) ℝ}
    (h : ∀ j ∈ s, DegLe i J a (f j)) : DegLe i J a (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add fun α hα =>
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) α hα

theorem prod {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial (Fin K) ℝ}
    (h : ∀ j ∈ s, DegLe i 0 0 (f j)) : DegLe i 0 0 (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (i := i) (a := 0) 1
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem var {h : Fin K} (hi : h ≠ i) : DegLe i 0 0 (X h : MvPolynomial (Fin K) ℝ) := by
  classical
  intro α hα
  rw [support_X, Finset.mem_singleton] at hα
  simp [hα, hi]

theorem var_self : DegLe i 0 1 (X i : MvPolynomial (Fin K) ℝ) := by
  classical
  intro α hα
  rw [support_X, Finset.mem_singleton] at hα
  simp [hα]

theorem det {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n (MvPolynomial (Fin K) ℝ)}
    (h : ∀ j k, DegLe i 0 0 (M j k)) : DegLe i 0 0 M.det := by
  rw [det_apply']
  refine sum _ fun σ _ => ?_
  have h1 := (prod Finset.univ fun j _ => h (σ j) j).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  simpa using h1

open Classical in
/-- A derivative in the variable `i` lowers the degree. -/
theorem pderiv (h : DegLe i J a q) (b : Fin K) :
    DegLe i (J + if b = i then 1 else 0) a (pderiv b q) := by
  intro α hα
  rw [mem_support_iff, coeff_pderiv] at hα
  have h1 := h _ (mem_support_iff.2 (left_ne_zero_of_mul hα))
  rw [Finsupp.add_apply, Finsupp.single_apply] at h1
  omega

/-- The determinant is of degree one in a variable that multiplies a form of rank one. -/
theorem det_rankOne {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (MvPolynomial (Fin K) ℝ)} (hA : ∀ j k, DegLe i 0 0 (A j k)) (u : n → ℝ) :
    DegLe i 0 1 (A + (X i : MvPolynomial (Fin K) ℝ) • (vecMulVec u u).map C).det := by
  let c : n → MvPolynomial (Fin K) ℝ := fun j => C (u j)
  let M (w : n → MvPolynomial (Fin K) ℝ) (z : MvPolynomial (Fin K) ℝ) :
      Matrix (n ⊕ Unit) (n ⊕ Unit) (MvPolynomial (Fin K) ℝ) :=
    fromBlocks A (replicateCol Unit w) (replicateRow Unit c) (of fun _ _ => z)
  have hc : ∀ j, DegLe i 0 0 (c j) := fun j => const _
  have hM {w z} (hw : ∀ j, DegLe i 0 0 (w j)) (hz : DegLe i 0 0 z) : DegLe i 0 0 (M w z).det := by
    refine det fun j k => ?_
    rcases j with j | j <;> rcases k with k | k
    exacts [hA j k, hw j, hc k, hz]
  have h1 : (A + (X i : MvPolynomial (Fin K) ℝ) • (vecMulVec u u).map C).det =
      (M (fun j => -(X i * c j)) 1).det := by
    have : (of fun _ _ => 1 : Matrix Unit Unit (MvPolynomial (Fin K) ℝ)) = 1 :=
      Matrix.ext fun _ _ => by simp
    simp only [M, this, det_fromBlocks_one₂₂]
    congr 1
    refine Matrix.ext fun j k => ?_
    simp [c, vecMulVec_apply, Matrix.mul_apply]
    ring
  have h2 (w z) : M w z = (M 0 0).updateCol (Sum.inr ()) (Sum.elim w fun _ => z) := by
    refine Matrix.ext fun j k => ?_
    rcases j with j | j <;> rcases k with k | k <;> simp [M]
  have h3 : (M (fun j => -(X i * c j)) 1).det =
      X i * (M (fun j => -c j) 0).det + (M 0 1).det := by
    rw [h2, h2 (fun j => -c j), h2 0 1, ← det_updateCol_smul, ← det_updateCol_add]
    congr 2
    funext j
    rcases j with j | j <;> simp
  rw [h1, h3]
  exact ((var_self.mul (hM (fun j => (hc j).neg) zero)).mono le_rfl le_rfl).add
    ((hM (fun _ => zero) (const 1)).mono le_rfl zero_le_one)

end DegLe

/-! ### The two polynomials -/

namespace GaussForm

variable {L K : ℕ} (E : GaussForm L K) (d s : ℝ)

/-- The quadratic form with polynomials as entries. -/
noncomputable def polyQ : Matrix (Fin (L + 1)) (Fin (L + 1)) (MvPolynomial (Fin K) ℝ) :=
  ∑ h, (X h : MvPolynomial (Fin K) ℝ) • (E.B h).map C

/-- The determinant of the loop block. -/
noncomputable def polyU : MvPolynomial (Fin K) ℝ := 
  (E.polyQ.submatrix Fin.castSucc Fin.castSucc).det

/-- The determinant of the whole form. -/
noncomputable def polyV : MvPolynomial (Fin K) ℝ := E.polyQ.det

theorem map_polyQ (y : Fin K → ℝ) : E.polyQ.map (eval y) = E.Q y := by
  ext a b
  simp [polyQ, Q, Matrix.sum_apply]

theorem eval_polyU (y : Fin K → ℝ) : eval y E.polyU = (loopBlock (E.Q y)).det := by
  rw [polyU, RingHom.map_det, ← map_polyQ]
  rfl

theorem eval_polyV (y : Fin K → ℝ) : eval y E.polyV = (E.Q y).det := by
  rw [polyV, RingHom.map_det, ← map_polyQ]
  rfl

end GaussForm

/-- The integration over the loop momenta as a quotient of determinants. -/
theorem det_loopBlock_mul_schur {L : ℕ} {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hQ : Q.IsSymm) (h : (loopBlock Q).det ≠ 0) : (loopBlock Q).det * schur Q = Q.det := by
  have : Invertible (loopBlock Q) := (loopBlock Q).invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 h)
  let e : Fin L ⊕ Unit ≃ Fin (L + 1) :=
    ((Equiv.refl (Fin L)).sumCongr (finOneEquiv.symm)).trans finSumFinEquiv
  have he : Q.submatrix e e = fromBlocks (loopBlock Q)
      (of fun i _ => Q i.castSucc (Fin.last L)) (of fun _ i => Q (Fin.last L) i.castSucc)
      (of fun _ _ => Q (Fin.last L) (Fin.last L)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  rw [← det_submatrix_equiv_self e, he, det_fromBlocks₁₁]
  congr 1
  rw [det_unique, Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply, schur,
    invOf_eq_nonsing_inv]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg₂ (· * ·) (hQ.apply (Fin.last L) i.castSucc) rfl

/-! ### The common form of the derivatives -/

/-- The derivative of a polynomial in one variable. -/
theorem hasDerivAt_eval_update_real {K : ℕ} (q : MvPolynomial (Fin K) ℝ) (y : Fin K → ℝ)
    (b : Fin K) : HasDerivAt (fun r : ℝ => eval (Function.update y b r) q)
      (eval y (pderiv b q)) (y b) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (y b) a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p h hp =>
    by_cases hb : h = b
    · subst hb
      have h1 := hp.fun_mul (hasDerivAt_id' (y h))
      simp only [Function.update_eq_self] at h1
      simp only [map_mul, eval_X, Function.update_self, Derivation.leibniz, pderiv_X_self,
        smul_eq_mul, map_add, map_one]
      exact h1.congr_deriv (by ring)
    · have h1 := hp.mul_const (y h)
      simp only [map_mul, eval_X, Function.update_of_ne hb, Derivation.leibniz, pderiv_X_of_ne hb,
        smul_eq_mul, mul_zero, zero_add]
      exact h1.congr_deriv (by ring)

namespace GaussForm

variable {L K : ℕ} (E : GaussForm L K) (d s : ℝ)

/-- The factor `exp (-m · y - s V / U)`. -/
noncomputable def expo (y : Fin K → ℝ) : ℝ :=
  Real.exp (-(∑ h, y h * E.m h) - s * (eval y E.polyV / eval y E.polyU))

/-- **The sum of the terms** `q U ^ (-d / 2 - a) exp (-m · y - s V / U)`. -/
noncomputable def rep (l : List (MvPolynomial (Fin K) ℝ × ℕ)) (y : Fin K → ℝ) : ℝ :=
  (l.map fun t => eval y t.1 * eval y E.polyU ^ (-(d / 2) - t.2)).sum * E.expo s y

/-- The terms of minus the derivative of one term. -/
noncomputable def dTerm (b : Fin K) (t : MvPolynomial (Fin K) ℝ × ℕ) :
    List (MvPolynomial (Fin K) ℝ × ℕ) :=
  [(-pderiv b t.1 + C (E.m b) * t.1, t.2),
    (t.1 * (C (d / 2 + t.2) * pderiv b E.polyU + C s * pderiv b E.polyV), t.2 + 1),
    (C (-s) * (t.1 * E.polyV * pderiv b E.polyU), t.2 + 2)]

variable {E d s}

theorem hasDerivAt_expo (b : Fin K) {y : Fin K → ℝ} (hy : 0 < eval y E.polyU) :
    HasDerivAt (fun r => E.expo s (Function.update y b r))
      (-(E.m b + s * (eval y (pderiv b E.polyV) / eval y E.polyU - eval y E.polyV *
        eval y (pderiv b E.polyU) / eval y E.polyU ^ 2)) * E.expo s y) (y b) := by
  have hU := hasDerivAt_eval_update_real E.polyU y b
  have hV := hasDerivAt_eval_update_real E.polyV y b
  have e := Function.update_eq_self b y
  have h1 : HasDerivAt (fun r => ∑ h, Function.update y b r h * E.m h) (E.m b) (y b) := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (x := y b) (A := fun h (r : ℝ) =>
      Function.update y b r h * E.m h) (A' := fun h => if h = b then E.m b else 0) fun h _ => by
        by_cases hb : h = b
        · subst hb; simpa using (hasDerivAt_id (y h)).mul_const (E.m h)
        · simpa [hb] using hasDerivAt_const (y b) (y h * E.m h)
    simpa using this
  have h2 := (h1.neg.sub ((hV.div hU (by rw [e]; exact hy.ne')).const_mul s)).exp
  refine h2.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.div_apply, e, expo]
  field_simp
  ring

theorem hasDerivAt_rep (l : List (MvPolynomial (Fin K) ℝ × ℕ)) (b : Fin K) {y : Fin K → ℝ}
    (hy : 0 < eval y E.polyU) : HasDerivAt (fun r => E.rep d s l (Function.update y b r))
      (-E.rep d s (l.flatMap (E.dTerm d s b)) y) (y b) := by
  have e := Function.update_eq_self b y
  induction l with
  | nil => simpa [rep] using hasDerivAt_const (y b) (0 : ℝ)
  | cons t l ih =>
    have hQ := hasDerivAt_eval_update_real t.1 y b
    have hU := hasDerivAt_eval_update_real E.polyU y b
    have h1 := ((hQ.mul (hU.rpow_const (p := -(d / 2) - t.2) (.inl (by rw [e]; exact hy.ne')))).mul
      (E.hasDerivAt_expo (s := s) b hy)).add ih
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun r => ?_)
    · have hA (r : ℝ) (k : ℕ) (h : r = -(d / 2) - t.2 - 2 + k) : eval y E.polyU ^ r =
          eval y E.polyU ^ (-(d / 2) - t.2 - 2) * eval y E.polyU ^ k := by
        rw [h, Real.rpow_add_natCast hy.ne']
      simp only [Pi.mul_apply, e, rep, dTerm, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_mul, map_neg,
        eval_C]
      rw [hA (-(d / 2) - t.2) 2 (by push_cast; ring),
        hA (-(d / 2) - t.2 - 1) 1 (by push_cast; ring),
        hA (-(d / 2) - (t.2 + 1 : ℕ)) 1 (by push_cast; ring),
        hA (-(d / 2) - (t.2 + 2 : ℕ)) 0 (by push_cast; ring)]
      field_simp
      ring
    · simp [rep, add_mul]

variable (E d s)

/-- Where `U > 0`, the integral over the loop momenta has the common form. -/
theorem gauss_eq_rep (hE : ∀ h, (E.B h).IsSymm) {y : Fin K → ℝ} (hy : 0 < eval y E.polyU) :
    E.gauss d s y = E.rep d s [(1, 0)] y := by
  have hQ : (E.Q y).IsSymm := by
    simp only [Q, IsSymm, transpose_sum, transpose_smul]
    exact Finset.sum_congr rfl fun h _ => by rw [(hE h).eq]
  have h1 := det_loopBlock_mul_schur hQ (by rw [← eval_polyU]; exact hy.ne')
  rw [← eval_polyU, ← eval_polyV] at h1
  have h2 : schur (E.Q y) = eval y E.polyV / eval y E.polyU := by
    rw [← h1, mul_div_cancel_left₀ _ hy.ne']
  simp [gauss, rep, expo, h2, eval_polyU, neg_div]

/-- A variable of a line enters `U` and `V` at most linearly. -/
theorem degLe_polyUV {i : Fin K} {u : Fin (L + 1) → ℝ} (hu : E.B i = vecMulVec u u) :
    DegLe i 0 1 E.polyU ∧ DegLe i 0 1 E.polyV := by
  let A : Matrix (Fin (L + 1)) (Fin (L + 1)) (MvPolynomial (Fin K) ℝ) :=
    ∑ h ∈ Finset.univ.erase i, (X h : MvPolynomial (Fin K) ℝ) • (E.B h).map C
  have hA (j k) : DegLe i 0 0 (A j k) := by
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
    exact DegLe.sum _ fun h hh => by
      simpa using (DegLe.var (Finset.ne_of_mem_erase hh)).mul (DegLe.const (a := 0) _)
  have h1 : E.polyQ = A + (X i : MvPolynomial (Fin K) ℝ) • (vecMulVec u u).map C := by
    rw [polyQ, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hu]
  refine ⟨?_, ?_⟩
  · have h2 := DegLe.det_rankOne (A := A.submatrix Fin.castSucc Fin.castSucc)
      (fun j k => hA _ _) fun j => u j.castSucc
    rw [polyU, h1]
    exact h2
  · rw [polyV, h1]
    exact DegLe.det_rankOne hA u

open Classical in
/-- **The iterated derivatives have the common form.** -/
theorem exists_rep (hE : ∀ h, (E.B h).IsSymm) (k : Fin K → ℕ) :
    ∃ l : List (MvPolynomial (Fin K) ℝ × ℕ),
      (∀ y, 0 < eval y E.polyU → insPow k (fun y => (E.gauss d s y : ℂ)) y = E.rep d s l y) ∧
      ∀ i, (∃ u, E.B i = vecMulVec u u) → ∀ t ∈ l,
        DegLe i (if E.m i = 0 then k i else 0) t.2 t.1 := by
  refine insPow_induction (ι := Unit) (p := fun k f => ∃ l : List (MvPolynomial (Fin K) ℝ × ℕ),
    (∀ y, 0 < eval y E.polyU → f () y = E.rep d s l y) ∧
      ∀ i, (∃ u, E.B i = vecMulVec u u) → ∀ t ∈ l,
        DegLe i (if E.m i = 0 then k i else 0) t.2 t.1)
    (f := fun _ y => (E.gauss d s y : ℂ)) (fun k b f ⟨l, h1, h2⟩ => ?_)
    ⟨[(1, 0)], fun y hy => by rw [E.gauss_eq_rep d s hE hy], fun i _ t ht => ?_⟩ k
  · refine ⟨l.flatMap (E.dTerm d s b), fun y hy => ?_, fun i ⟨u, hu⟩ t ht => ?_⟩
    · have hc : Continuous fun y : Fin K → ℝ => eval y E.polyU := MvPolynomial.continuous_eval _
      have h5 : Filter.Tendsto (Function.update y b) (nhds (y b)) (nhds y) := by
        simpa using (continuous_const.update b continuous_id :
          Continuous (Function.update y b)).tendsto (y b)
      have h6 : (fun r => f () (Function.update y b r)) =ᶠ[nhds (y b)] fun r =>
          (E.rep d s l (Function.update y b r) : ℂ) :=
        (h5.eventually ((isOpen_lt continuous_const hc).mem_nhds hy)).mono fun r hr => h1 _ hr
      change -_root_.deriv (fun r => f () (Function.update y b r)) (y b) = _
      rw [h6.deriv_eq, (E.hasDerivAt_rep l b hy).ofReal_comp.deriv]
      simp
    · obtain ⟨t', ht', h3⟩ := List.mem_flatMap.1 ht
      have h4 := h2 i ⟨u, hu⟩ t' ht'
      obtain ⟨hU, hV⟩ := E.degLe_polyUV hu
      have hU' := hU.pderiv b
      have hV' := hV.pderiv b
      have hJ : (if E.m i = 0 then (k + Pi.single b 1 : Fin K → ℕ) i else 0) ≤
          (if E.m i = 0 then k i else 0) + if b = i then 1 else 0 := by
        by_cases hb : b = i
        · subst hb; split_ifs <;> simp_all
        · simp [hb]
      simp only [dTerm, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl
      · refine ((h4.pderiv b).neg.mono hJ le_rfl).add ?_
        by_cases hm : E.m b = 0
        · simpa [hm] using DegLe.zero
        · refine (h4.const_mul _).mono (le_of_eq ?_) le_rfl
          by_cases hb : b = i
          · subst hb; simp [hm]
          · simp [Pi.single_eq_of_ne' hb]
      · refine (h4.mul ((hU'.const_mul (d / 2 + t'.2)).add (hV'.const_mul s))).mono ?_ le_rfl
        simpa using hJ
      · refine (((h4.mul hV).mul hU').const_mul (-s)).mono ?_ le_rfl
        simpa using hJ
  · rw [List.mem_singleton] at ht
    subst ht
    simpa using DegLe.const (i := i) (a := 0) 1

end GaussForm

end QED.DimReg
