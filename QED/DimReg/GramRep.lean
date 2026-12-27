/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GramForm
public import QED.DimReg.GaussRep
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The derivatives of the integral over the loop momenta, for several external momenta

Let `U` be the determinant of the loop block of the quadratic form and `W` the polynomial with
`U * trace (G * schurExt Q) = W`. Then `gauss d G y = U ^ (-d / 2) exp (-m · y - W / U)`.

* `polyW G`: this polynomial. It is a sum over the entries of `G` of determinants of the loop block
  with one more row and one more column (`eval_polyW`);
* `degLe_polyUW`: the variable of a line enters `U` and `W` at most linearly;
* `rep l`: the sum of the terms `q U ^ (-d / 2 - a) exp (-m · y - W / U)` for `(q, a)` in `l`;
* `exists_rep`: where `U > 0`, each iterated derivative of `gauss` is such a sum. If the variable
  `i` belongs to a line, then `DegLe i J a q` holds with `J` the number of derivatives in the
  variable `i` if the constant `m i` is `0`, and with `J = 0` otherwise.
-/

@[expose] public section

open Matrix Set MvPolynomial QED.DimReg.F3cJet

namespace QED.DimReg

namespace DegLe

variable {K : ℕ} {i : Fin K}

/-- The determinant is of degree one in a variable that multiplies a matrix of rank one. -/
theorem det_rankOne_two {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (MvPolynomial (Fin K) ℝ)} (hA : ∀ j k, DegLe i 0 0 (A j k)) (u v : n → ℝ) :
    DegLe i 0 1 (A + (X i : MvPolynomial (Fin K) ℝ) • (vecMulVec u v).map C).det := by
  let c : n → MvPolynomial (Fin K) ℝ := fun j => C (u j)
  let c' : n → MvPolynomial (Fin K) ℝ := fun j => C (v j)
  let M (w : n → MvPolynomial (Fin K) ℝ) (z : MvPolynomial (Fin K) ℝ) :
      Matrix (n ⊕ Unit) (n ⊕ Unit) (MvPolynomial (Fin K) ℝ) :=
    fromBlocks A (replicateCol Unit w) (replicateRow Unit c') (of fun _ _ => z)
  have hc : ∀ j, DegLe i 0 0 (c j) := fun j => const _
  have hc' : ∀ j, DegLe i 0 0 (c' j) := fun j => const _
  have hM {w z} (hw : ∀ j, DegLe i 0 0 (w j)) (hz : DegLe i 0 0 z) : DegLe i 0 0 (M w z).det := by
    refine det fun j k => ?_
    rcases j with j | j <;> rcases k with k | k
    exacts [hA j k, hw j, hc' k, hz]
  have h1 : (A + (X i : MvPolynomial (Fin K) ℝ) • (vecMulVec u v).map C).det =
      (M (fun j => -(X i * c j)) 1).det := by
    have : (of fun _ _ => 1 : Matrix Unit Unit (MvPolynomial (Fin K) ℝ)) = 1 :=
      Matrix.ext fun _ _ => by simp
    simp only [M, this, det_fromBlocks_one₂₂]
    congr 1
    refine Matrix.ext fun j k => ?_
    simp [c, c', vecMulVec_apply, Matrix.mul_apply]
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

namespace GramForm

variable {L Z K : ℕ} (E : GramForm L Z K) (d : ℝ) (G : Matrix (Fin Z) (Fin Z) ℝ)

/-- The quadratic form with polynomials as entries. -/
noncomputable def polyQ : Matrix (Fin L ⊕ Fin Z) (Fin L ⊕ Fin Z) (MvPolynomial (Fin K) ℝ) :=
  ∑ h, (X h : MvPolynomial (Fin K) ℝ) • (E.B h).map C

/-- The determinant of the loop block. -/
noncomputable def polyU : MvPolynomial (Fin K) ℝ := E.polyQ.toBlocks₁₁.det

/-- The loop momenta and the external momentum `a`. -/
def border (L : ℕ) {Z : ℕ} (a : Fin Z) : Fin L ⊕ Unit → Fin L ⊕ Fin Z :=
  Sum.elim .inl fun _ => .inr a

/-- The numerator of `trace (G * schurExt Q)` over the determinant of the loop block. -/
noncomputable def polyW : MvPolynomial (Fin K) ℝ :=
  ∑ a, ∑ b, C (G a b) * (E.polyQ.submatrix (border L b) (border L a)).det

theorem map_polyQ (y : Fin K → ℝ) : E.polyQ.map (eval y) = E.Q y := by
  ext a b
  simp [polyQ, Q, Matrix.sum_apply]

theorem eval_polyU (y : Fin K → ℝ) : eval y E.polyU = (E.Q y).toBlocks₁₁.det := by
  rw [polyU, RingHom.map_det, ← map_polyQ]
  rfl

end GramForm

/-- An entry of `schurExt` as a quotient of determinants. -/
theorem det_mul_schurExt {L Z : ℕ} {Q : Matrix (Fin L ⊕ Fin Z) (Fin L ⊕ Fin Z) ℝ}
    (h : Q.toBlocks₁₁.det ≠ 0) (a b : Fin Z) : Q.toBlocks₁₁.det * schurExt Q b a =
      (Q.submatrix (GramForm.border L b) (GramForm.border L a)).det := by
  have : Invertible Q.toBlocks₁₁ := Q.toBlocks₁₁.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 h)
  have he : Q.submatrix (GramForm.border L b) (GramForm.border L a) = fromBlocks Q.toBlocks₁₁
      (of fun i _ => Q (.inl i) (.inr a)) (of fun _ i => Q (.inr b) (.inl i))
      (of fun _ _ => Q (.inr b) (.inr a)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  rw [he, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  refine congrArg _ ?_
  rw [det_unique]
  rfl

namespace GramForm

variable {L Z K : ℕ} (E : GramForm L Z K) (d : ℝ) (G : Matrix (Fin Z) (Fin Z) ℝ)

theorem eval_polyW {y : Fin K → ℝ} (hy : (E.Q y).toBlocks₁₁.det ≠ 0) :
    eval y (E.polyW G) = (E.Q y).toBlocks₁₁.det * (G * schurExt (E.Q y)).trace := by
  have h (a b : Fin Z) : eval y (E.polyQ.submatrix (border L b) (border L a)).det =
      (E.Q y).toBlocks₁₁.det * schurExt (E.Q y) b a := by
    rw [det_mul_schurExt hy, RingHom.map_det, ← map_polyQ]
    rfl
  simp only [polyW, map_sum, map_mul, eval_C, h, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end GramForm

/-! ### The common form of the derivatives -/

namespace GramForm

variable {L Z K : ℕ} (E : GramForm L Z K) (d : ℝ) (G : Matrix (Fin Z) (Fin Z) ℝ)

/-- The factor `exp (-m · y - W / U)`. -/
noncomputable def expo (y : Fin K → ℝ) : ℝ :=
  Real.exp (-(∑ h, y h * E.m h) - eval y (E.polyW G) / eval y E.polyU)

/-- **The sum of the terms** `q U ^ (-d / 2 - a) exp (-m · y - W / U)`. -/
noncomputable def rep (l : List (MvPolynomial (Fin K) ℝ × ℕ)) (y : Fin K → ℝ) : ℝ :=
  (l.map fun t => eval y t.1 * eval y E.polyU ^ (-(d / 2) - t.2)).sum * E.expo G y

/-- The terms of minus the derivative of one term. -/
noncomputable def dTerm (b : Fin K) (t : MvPolynomial (Fin K) ℝ × ℕ) :
    List (MvPolynomial (Fin K) ℝ × ℕ) :=
  [(-pderiv b t.1 + C (E.m b) * t.1, t.2),
    (t.1 * (C (d / 2 + t.2) * pderiv b E.polyU + pderiv b (E.polyW G)), t.2 + 1),
    (-(t.1 * E.polyW G * pderiv b E.polyU), t.2 + 2)]

variable {E d G}

theorem hasDerivAt_expo (b : Fin K) {y : Fin K → ℝ} (hy : 0 < eval y E.polyU) :
    HasDerivAt (fun r => E.expo G (Function.update y b r))
      (-(E.m b + (eval y (pderiv b (E.polyW G)) / eval y E.polyU - eval y (E.polyW G) *
        eval y (pderiv b E.polyU) / eval y E.polyU ^ 2)) * E.expo G y) (y b) := by
  have hU := hasDerivAt_eval_update_real E.polyU y b
  have hV := hasDerivAt_eval_update_real (E.polyW G) y b
  have e := Function.update_eq_self b y
  have h1 : HasDerivAt (fun r => ∑ h, Function.update y b r h * E.m h) (E.m b) (y b) := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (x := y b) (A := fun h (r : ℝ) =>
      Function.update y b r h * E.m h) (A' := fun h => if h = b then E.m b else 0) fun h _ => by
        by_cases hb : h = b
        · subst hb; simpa using (hasDerivAt_id (y h)).mul_const (E.m h)
        · simpa [hb] using hasDerivAt_const (y b) (y h * E.m h)
    simpa using this
  have h2 := (h1.neg.sub (hV.div hU (by rw [e]; exact hy.ne'))).exp
  refine h2.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.div_apply, e, expo]
  field_simp
  ring

theorem hasDerivAt_rep (l : List (MvPolynomial (Fin K) ℝ × ℕ)) (b : Fin K) {y : Fin K → ℝ}
    (hy : 0 < eval y E.polyU) : HasDerivAt (fun r => E.rep d G l (Function.update y b r))
      (-E.rep d G (l.flatMap (E.dTerm d G b)) y) (y b) := by
  have e := Function.update_eq_self b y
  induction l with
  | nil => simpa [rep] using hasDerivAt_const (y b) (0 : ℝ)
  | cons t l ih =>
    have hQ := hasDerivAt_eval_update_real t.1 y b
    have hU := hasDerivAt_eval_update_real E.polyU y b
    have h1 := ((hQ.mul (hU.rpow_const (p := -(d / 2) - t.2) (.inl (by rw [e]; exact hy.ne')))).mul
      (E.hasDerivAt_expo (G := G) b hy)).add ih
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

variable (E d G)

/-- Where `U > 0`, the integral over the loop momenta has the common form. -/
theorem gauss_eq_rep {y : Fin K → ℝ} (hy : 0 < eval y E.polyU) :
    E.gauss d G y = E.rep d G [(1, 0)] y := by
  have h0 : (E.Q y).toBlocks₁₁.det ≠ 0 := by rw [← eval_polyU]; exact hy.ne'
  have h2 : (G * schurExt (E.Q y)).trace = eval y (E.polyW G) / eval y E.polyU := by
    rw [E.eval_polyW G h0, eval_polyU, mul_div_cancel_left₀ _ h0]
  simp [gauss, rep, expo, h2, eval_polyU, neg_div]

/-- A variable of a line enters `U` and `W` at most linearly. -/
theorem degLe_polyUW {i : Fin K} {u : Fin L ⊕ Fin Z → ℝ} (hu : E.B i = vecMulVec u u) :
    DegLe i 0 1 E.polyU ∧ DegLe i 0 1 (E.polyW G) := by
  let A : Matrix (Fin L ⊕ Fin Z) (Fin L ⊕ Fin Z) (MvPolynomial (Fin K) ℝ) :=
    ∑ h ∈ Finset.univ.erase i, (X h : MvPolynomial (Fin K) ℝ) • (E.B h).map C
  have hA (j k) : DegLe i 0 0 (A j k) := by
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
    exact DegLe.sum _ fun h hh => by
      simpa using (DegLe.var (Finset.ne_of_mem_erase hh)).mul (DegLe.const (a := 0) _)
  have h1 : E.polyQ = A + (X i : MvPolynomial (Fin K) ℝ) • (vecMulVec u u).map C := by
    rw [polyQ, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hu]
  refine ⟨?_, DegLe.sum _ fun a _ => DegLe.sum _ fun b _ => DegLe.const_mul _ ?_⟩
  · rw [polyU, h1]
    exact DegLe.det_rankOne_two (A := A.toBlocks₁₁) (fun j k => hA _ _) (fun j => u (.inl j))
      fun j => u (.inl j)
  · rw [h1]
    exact DegLe.det_rankOne_two (A := A.submatrix (border L b) (border L a))
      (fun j k => hA _ _) (fun j => u (border L b j)) fun j => u (border L a j)

open Classical in
/-- **The iterated derivatives have the common form.** -/
theorem exists_rep (k : Fin K → ℕ) :
    ∃ l : List (MvPolynomial (Fin K) ℝ × ℕ),
      (∀ y, 0 < eval y E.polyU → insPow k (fun y => (E.gauss d G y : ℂ)) y = E.rep d G l y) ∧
      ∀ i, (∃ u, E.B i = vecMulVec u u) → ∀ t ∈ l,
        DegLe i (if E.m i = 0 then k i else 0) t.2 t.1 := by
  refine insPow_induction (ι := Unit) (p := fun k f => ∃ l : List (MvPolynomial (Fin K) ℝ × ℕ),
    (∀ y, 0 < eval y E.polyU → f () y = E.rep d G l y) ∧
      ∀ i, (∃ u, E.B i = vecMulVec u u) → ∀ t ∈ l,
        DegLe i (if E.m i = 0 then k i else 0) t.2 t.1)
    (f := fun _ y => (E.gauss d G y : ℂ)) (fun k b f ⟨l, h1, h2⟩ => ?_)
    ⟨[(1, 0)], fun y hy => by rw [E.gauss_eq_rep d G hy], fun i _ t ht => ?_⟩ k
  · refine ⟨l.flatMap (E.dTerm d G b), fun y hy => ?_, fun i ⟨u, hu⟩ t ht => ?_⟩
    · have hc : Continuous fun y : Fin K → ℝ => eval y E.polyU := MvPolynomial.continuous_eval _
      have h5 : Filter.Tendsto (Function.update y b) (nhds (y b)) (nhds y) := by
        simpa using (continuous_const.update b continuous_id :
          Continuous (Function.update y b)).tendsto (y b)
      have h6 : (fun r => f () (Function.update y b r)) =ᶠ[nhds (y b)] fun r =>
          (E.rep d G l (Function.update y b r) : ℂ) :=
        (h5.eventually ((isOpen_lt continuous_const hc).mem_nhds hy)).mono fun r hr => h1 _ hr
      change -_root_.deriv (fun r => f () (Function.update y b r)) (y b) = _
      rw [h6.deriv_eq, (E.hasDerivAt_rep l b hy).ofReal_comp.deriv]
      simp
    · obtain ⟨t', ht', h3⟩ := List.mem_flatMap.1 ht
      have h4 := h2 i ⟨u, hu⟩ t' ht'
      obtain ⟨hU, hV⟩ := E.degLe_polyUW G hu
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
      · refine (h4.mul ((hU'.const_mul (d / 2 + t'.2)).add hV')).mono ?_ le_rfl
        simpa using hJ
      · refine (((h4.mul hV).mul hU').neg).mono ?_ le_rfl
        simpa using hJ
  · rw [List.mem_singleton] at ht
    subst ht
    simpa using DegLe.const (i := i) (a := 0) 1

end GramForm

end QED.DimReg
