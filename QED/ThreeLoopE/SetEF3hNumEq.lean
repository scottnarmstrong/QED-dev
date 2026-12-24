/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hSharpLift
public import QED.ThreeLoopE.SetEF3hNumChk
import all QED.ThreeLoopE.SetEF3jLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The numerator of f3h in block variables, for every dimension

`fhNum_block` compares two polynomials in `d` of degree at most `11`. They agree at `d = 1, …, 12`
by the checks of `SetEF3hNumChk`. `fhBare_eq_termUv` is the same fact for the unsubtracted density.
-/

public section

namespace QED.ThreeLoopE.SetEF3h

open MvPolynomial QED.Algebra.IBPCert SetEGauss SetEF3j QED.ChainProof

/-- The six block variables `w₁ / 2, x₁, w₂ / 2, x₂, r / 2, y`, and `d`. -/
@[expose] noncomputable def hZ (d : ℂ) (α : Fin 6 → ℝ) : Fin 10 → ℂ :=
  let b := α 3 + fhDel true true α
  ![(fhPtC α).w₁ / 2, (fhPtC α).x₁, (fhPtC α).w₂ / 2, (fhPtC α).x₂, ((1 / (α 0 + b) : ℝ) : ℂ) / 2,
    ((b / (α 0 + b) : ℝ) : ℂ), 0, 0, 0, d]

/-- The means and half covariances in block variables. -/
theorem gPt_fh (d : ℂ) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) (v : Fin 9) :
    gPt fhLine fhExt d (fhPad α) v.castSucc = hVal (hZ d α) (eVal (hB.getD v [])) := by
  have h1 : (α 1 + α 4 : ℂ) ≠ 0 := mod_cast (add_pos (h 1) (h 4)).ne'
  have h2 : (α 2 + α 5 : ℂ) ≠ 0 := mod_cast (add_pos (h 2) (h 5)).ne'
  have hb := add_pos_of_pos_of_nonneg (h 3) (fhDel_nonneg h true true)
  simp only [hLit, gPt, gS, gC, gU_fh h, hZ]
  obtain ⟨b, e⟩ : ∃ b, α 3 + fhDel true true α = b := ⟨_, rfl⟩
  rw [e] at hb ⊢
  have h3 : (α 0 + b : ℂ) ≠ 0 := mod_cast (add_pos (h 0) hb).ne'
  have e3 : α 3 = b - (α 1 * α 4 / (α 1 + α 4) + α 2 * α 5 / (α 2 + α 5)) := by
    rw [← e]; simp [fhDel]
  fin_cases v <;> simp [hB, Fin.prod_univ_succ, fhPtC, fhPt, fhU, gMat, gVec, fhLine, fhExt, fhPad,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, SetDModel.domVar, e3]
    <;> field_simp <;> ring

/-- One insertion raises the degree in `d` by at most one. -/
private theorem degreeOf_gOp (i : Fin 9) {N : ℕ} {P : MvPolynomial (Fin 10) ℤ}
    (h : degreeOf 9 P ≤ N) : degreeOf 9 (gOp fhLine fhExt i P) ≤ N + 1 := by
  have hm {P Q : MvPolynomial (Fin 10) ℤ} {a b c : ℕ} (hP : degreeOf 9 P ≤ a)
      (hQ : degreeOf 9 Q ≤ b) (h : a + b ≤ c) : degreeOf 9 (P * Q) ≤ c :=
    (degreeOf_mul_le _ _ _).trans ((add_le_add hP hQ).trans h)
  have h0 : ∀ P ∈ supported ℤ {x : Fin 10 | x ≠ 9}, degreeOf 9 P ≤ 0 := fun P hP => by
    refine degreeOf_le_iff.2 fun m hm => not_lt.1 fun h9 => mem_supported.1 hP
      ((mem_vars_iff_mem_support _).2 ⟨m, hm, Finsupp.mem_support_iff.2 h9.ne'⟩) rfl
  have hC : ∀ c, C c ∈ supported ℤ {x : Fin 10 | x ≠ 9} := fun c => Subalgebra.algebraMap_mem _ c
  have hS : gLS fhLine i ∈ supported ℤ {x : Fin 10 | x ≠ 9} := sum_mem fun j _ =>
    mul_mem (hC _) (X_mem_supported.2 (by fin_cases j <;> decide))
  have hc : ∀ j, gLC fhLine i j ∈ supported ℤ {x : Fin 10 | x ≠ 9} := fun j => sum_mem fun k _ =>
    mul_mem (hC _) (X_mem_supported.2 (by fin_cases j <;> fin_cases k <;> decide))
  refine (degreeOf_sub_le _ _ _).trans (max_le (hm (a := 1) ?_ h (by omega)) ((degreeOf_sum_le
    _ _ _).trans (Finset.sup_le fun x _ => hm (a := 0) (b := N) (h0 _ ?_) ?_ (by omega))))
  · rw [gMul, sub_add]
    refine (degreeOf_sub_le _ _ _).trans (max_le (hm (degreeOf_X_self 9).le
      (h0 _ (sum_mem fun j _ => mul_mem (hC _) (hc j))) le_rfl) ((h0 _ ?_).trans zero_le_one))
    exact sub_mem (pow_mem hS 2) (mul_mem (mul_mem (hC 2) (hC _)) hS)
  · fin_cases x <;> first | exact zero_mem _ |
      exact mul_mem (mul_mem (hC 2) (hc _)) (sub_mem (hC (fhExt i)) hS) |
      exact mul_mem (mul_mem (neg_mem (hC 2)) (hc _)) (hc _)
  · refine degreeOf_le_iff.2 fun m hm => ?_
    rw [mem_support_iff, coeff_pderiv] at hm
    exact (Nat.le_add_right _ _).trans
      (degreeOf_le_iff.1 h _ (mem_support_iff.2 (left_ne_zero_of_mul hm)))

private theorem degreeOf_gOpPow (k : Fin 9 → ℕ) :
    degreeOf 9 (gOpPow fhLine fhExt k) ≤ ((List.finRange 9).map k).sum := by
  unfold gOpPow
  induction List.finRange 9 with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons, add_comm]
    generalize k i = m
    induction m with
    | zero => exact ih
    | succ m im => rw [Function.iterate_succ_apply']; exact degreeOf_gOp i im

/-- The value at a point is a polynomial in the last coordinate. -/
private theorem jDeg_aeval {N : ℕ} {P : MvPolynomial (Fin 10) ℤ} (h : degreeOf 9 P ≤ N)
    (β : Fin 9 → ℝ) : JDeg N fun d => aeval (gPt fhLine fhExt d β) P := by
  refine ⟨∑ m ∈ P.support, Polynomial.C (P.coeff m * ∏ x : Fin 9,
    gPt fhLine fhExt 0 β x.castSucc ^ m x.castSucc) * Polynomial.X ^ m 9,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (degreeOf_le_iff.1 h m hm), fun d => ?_⟩
  have e (x : Fin 9) : gPt fhLine fhExt d β x.castSucc = gPt fhLine fhExt 0 β x.castSucc := by
    fin_cases x <;> simp [gPt]
  have e9 : gPt fhLine fhExt d β (Fin.last 9) = d := rfl
  beta_reduce
  rw [aeval_def, eval₂_eq', Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_castSucc, e, e9, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ← mul_assoc]
  trivial

private theorem jDeg_fhNum (β : Fin 9 → ℝ) :
    JDeg 11 fun d => aeval (gPt fhLine fhExt d β) fhNum := by
  have hb : ∀ t ∈ fhLabels, t.2.length - 1 + ((List.finRange 9).map (gPow fhNuL t.1)).sum ≤ 11 := by
    decide +kernel
  have h := JDeg.listSum (N := 11) (fun (t : List ℤ × Poly) d => (fhLiftSign t.1 : ℂ) *
    Poly.eval d t.2 * aeval (gPt fhLine fhExt d β) (gOpPow fhLine fhExt (gPow fhNuL t.1))) fhLabels
    fun t ht => (((JDeg.const _).mul (JDeg.poly t.2)).mul
      (jDeg_aeval (degreeOf_gOpPow _) β)).mono (by rw [zero_add]; exact hb t ht)
  refine h.imp fun p hp => ⟨hp.1, fun d => Eq.trans ?_ (hp.2 d)⟩
  simp [fhNum, map_list_sum, Function.comp_def, aeval_gDim, show gPt _ _ d β 9 = d from rfl]

private theorem jDeg_step {N : ℕ} {f A B C : ℂ → ℂ} (hA : JDeg N A) (hB : JDeg N B) (hC : JDeg N C)
    (b c : ℂ) (h : ∀ d, f d = A d + b * B d + c * C d) : JDeg N f := by
  obtain ⟨p, hp, hp'⟩ := hA; obtain ⟨q, hq, hq'⟩ := hB; obtain ⟨r, hr, hr'⟩ := hC
  refine ⟨p + Polynomial.C b * q + Polynomial.C c * r, Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le hp ((Polynomial.natDegree_C_mul_le _ _).trans hq))
    ((Polynomial.natDegree_C_mul_le _ _).trans hr), fun d => ?_⟩
  simp [h, hp', hq', hr']

private theorem jDeg_mom (r y : ℂ) : ∀ i j m l, JDeg (i + j + m) fun d => fhMomA d r y i j m l
  | 0, 0, m, l => by
    have h : JDeg m fun d => ∏ t ∈ Finset.range m, (d / 2 + ((l / 2 : ℕ) : ℂ) + (t : ℂ)) :=
      ⟨∏ t ∈ Finset.range m, (Polynomial.C (1 / 2) * Polynomial.X +
        Polynomial.C (((l / 2 : ℕ) : ℂ) + t)), (Polynomial.natDegree_prod_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ 1 fun t _ => Polynomial.natDegree_linear_le).trans
          (by simp)), fun d => by
        rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun t _ => by simp; ring⟩
    simp only [fhMomA, fhGauss]
    split_ifs
    exacts [((JDeg.const _).mul h).mono (by omega), (JDeg.const 0).mono (by omega)]
  | 0, j + 1, m, l => jDeg_step ((jDeg_mom r y 0 j (m + 1) l).mono (by omega))
      ((jDeg_mom r y 0 j m (l + 1)).mono (by omega)) ((jDeg_mom r y 0 j m l).mono (by omega))
      (2 * (1 - y)) (2 * y - y ^ 2) fun d => by rw [fhMomA]
  | i + 1, j, m, l => jDeg_step ((jDeg_mom r y i j (m + 1) l).mono (by omega))
      ((jDeg_mom r y i j m (l + 1)).mono (by omega)) ((jDeg_mom r y i j m l).mono (by omega))
      (-(2 * y)) (-y ^ 2) fun d => by rw [fhMomA]; ring

private theorem jDeg_fhEv (v : FHPt ℂ) (r y : ℂ) :
    JDeg 10 fun d => fhEv d v (fhMom d r y) fhTabN := by
  have hb : ∀ t ∈ fhTabN, t.2.length - 1 + ((t.1.getD 4 0).toNat + (t.1.getD 5 0).toNat) ≤ 10 := by
    decide +kernel
  revert hb
  induction fhTabN with
  | nil => exact fun _ => (JDeg.const 0).mono (by omega)
  | cons t T ih =>
    intro hb
    refine jDeg_step (A := fun d => Poly.eval d t.2 * fhMon v (fhMom d r y) t.1) ?_
      (ih fun u hu => hb u (List.mem_cons_of_mem _ hu)) ((JDeg.const 0).mono (by omega)) 1 0
      fun d => by simp [fhEv]
    refine ((JDeg.poly t.2).mul ?_).mono (hb t List.mem_cons_self)
    generalize t.1 = u
    unfold fhMon
    split
    exacts [((JDeg.const _).mul (jDeg_mom r y _ _ 0 0)).mono (by simp),
      (JDeg.const 0).mono (by omega)]

/-- **The numerator of f3h in block variables, for every dimension**: the Gaussian mean of the
lifted labels is `d - 2` times the table `fhTabN`. -/
theorem fhNum_block (d : ℂ) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) :
    aeval (gPt fhLine fhExt d (fhPad α)) fhNum = (d - 2) *
      fhEv d (fhPtC α) (fhM d (α 3 + fhDel true true α) α) fhTabN := by
  let b := α 3 + fhDel true true α
  have hd : JDeg 1 fun d => d - 2 := ⟨Polynomial.X - Polynomial.C 2, by
    rw [Polynomial.natDegree_X_sub_C], fun d => by simp⟩
  obtain ⟨p, hp, hp'⟩ := jDeg_fhNum (fhPad α)
  obtain ⟨q, hq, hq'⟩ := hd.mul (jDeg_fhEv (fhPtC α) ((1 / (α 0 + b) : ℝ) : ℂ) (b / (α 0 + b) : ℝ))
  have e (m : ℤ) (hm : hChk m = true) := hChk_sound hm (x := gPt fhLine fhExt m (fhPad α))
    (z := hZ m α) rfl rfl (gPt_fh _ h)
  have h0 : p - q = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun n : Fin 12 => (((n.val + 1 : ℕ) : ℤ) : ℂ)) (fun m n h => Fin.ext (by simpa using h))
    (fun n => by
      rw [Polynomial.eval_sub, ← hp', ← hq', sub_eq_zero]
      refine (e _ (hChk_all n)).trans ?_
      simp [hPt, hZ, fhPtC, b, mul_div_cancel₀])
    ((Polynomial.natDegree_sub_le_of_le hp hq).trans_lt (by simp))
  exact (hp' d).trans ((congrArg _ (sub_eq_zero.1 h0)).trans (hq' d).symm)

/-- **The unsubtracted density of f3h is its form in block variables**, the term `1` of the forest
formula, for every dimension. -/
theorem fhBare_eq_termUv (d : ℂ) {α : Fin 6 → ℝ} (h : ∀ i, 0 < α i) :
    fhBare d α = fhTermUv .one d α := by
  rw [fhBare_shape d h, fhNum_block d h]
  simp only [fhTermUv, fhShape, fhNumUv, FHUv.hasA, FHUv.hasB, Bool.not_false]
  ring

end QED.ThreeLoopE.SetEF3h
