/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Ct.Factor
public import QED.FourLoop.SetThree.Num.Ct.Exist

/-!
# The Gaussian integrals of the factors of the counterterms

The function `gauss` of the sectors of `probOne` and `probTwo` without a massive photon is the
function `gauss` of the families `f1a`, `f2a` and `f2b`, and the sectors with a massive photon
arise from these sectors by the change of one mass.
-/

public section

open QED.DimReg QED.DimReg.Sector QED.DimReg.GaussCert QED.DimReg.ThreeLoop QED.DimReg.F3cJet
open QED.ThreeLoopE Matrix

namespace QED.FourLoop.SetThree.Num

/-- The function `gauss` for the external square `-1` by two polynomials. -/
theorem gauss_of {l K : ℕ} {E : GaussForm l K} {y : Fin K → ℝ} {U Φ : ℝ} (d : ℝ)
    (hU : (loopBlock (E.Q y)).det = U) (h0 : 0 < U)
    (hS : schur (E.Q y) = ∑ h, y h * E.m h - Φ / U) :
    (E.gauss d (-1) y : ℂ) = (U : ℂ) ^ (-(d : ℂ) / 2) * (Real.exp (-(Φ / U)) : ℂ) := by
  rw [GaussForm.gauss, hU, hS, Complex.ofReal_mul, Complex.ofReal_cpow h0.le]
  congr 2
  · push_cast; rfl
  · congr 1; ring

theorem schur_one (Q : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) :
    schur Q = Q 1 1 - Q 0 1 * Q 0 1 / Q 0 0 := by
  have h1 : (Fin.last 1 : Fin (1 + 1)) = 1 := rfl
  have h2 : (Fin.castSucc 0 : Fin (1 + 1)) = 0 := rfl
  simp only [schur, h1, dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, inv_def, det_unique, adjugate_subsingleton, Matrix.smul_apply,
    one_apply_eq, loopBlock, submatrix_apply, h2, Ring.inverse_eq_inv', smul_eq_mul]
  ring

theorem det_one (Q : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) : (loopBlock Q).det = Q 0 0 := by
  rw [det_unique]; rfl

theorem det_two (Q : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) :
    (loopBlock Q).det = Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 := by
  rw [det_fin_two]; rfl

theorem schur_two (Q : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) :
    schur Q = Q 2 2 - (Q 0 2 * (Q 1 1 * Q 0 2 - Q 0 1 * Q 1 2) +
      Q 1 2 * (Q 0 0 * Q 1 2 - Q 1 0 * Q 0 2)) / (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) := by
  have h1 : (Fin.last 2 : Fin (2 + 1)) = 2 := rfl
  have h2 : (Fin.castSucc 0 : Fin (2 + 1)) = 0 := rfl
  have h3 : (Fin.castSucc 1 : Fin (2 + 1)) = 1 := rfl
  rw [schur, inv_def, det_two, adjugate_fin_two]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.smul_apply, loopBlock, submatrix_apply,
    h1, h2, h3, Ring.inverse_eq_inv', smul_eq_mul, of_apply, cons_val_zero, cons_val_one]
  ring

/-- The lines of `f1a` without a massive photon. -/
noncomputable abbrev formOne (t : ℝ) : GaussForm 1 2 := (probOne.sec 0).form 1 t

/-- The lines of `f2a` without a massive photon. -/
noncomputable abbrev formA (t : ℝ) : GaussForm 2 5 := (probTwo.sec 0).form 2 t

/-- The lines of `f2b` without a massive photon. -/
noncomputable abbrev formB (t : ℝ) : GaussForm 2 5 := (probTwo.sec 3).form 2 t

theorem Q_apply {l K : ℕ} (E : GaussForm l K) (y : Fin K → ℝ) (i j) :
    E.Q y i j = ∑ h, y h * E.B h i j := by
  simp only [GaussForm.Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem det_formOne (t : ℝ) (β : Fin 2 → ℝ) :
    (loopBlock ((formOne t).Q β)).det = ZPoly.eval f1aJet.U β := by
  rw [det_one, Q_apply]
  simp [formOne, Sec.form, Prob.sec, probOne, Sec.var, Var.mat, f1aJet, f1Split, ZPoly.ofN, mono,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

theorem det_formA (t : ℝ) (β : Fin 5 → ℝ) :
    (loopBlock ((formA t).Q β)).det = ZPoly.eval f2aJet.U β := by
  rw [det_two]
  simp only [Q_apply]
  simp [formA, Sec.form, Prob.sec, probTwo, Sec.var, Var.mat, f2aJet, f2aU, ZPoly.ofN, mono,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

theorem det_formB (t : ℝ) (β : Fin 5 → ℝ) :
    (loopBlock ((formB t).Q β)).det = ZPoly.eval f2bJet.U β := by
  rw [det_two]
  simp only [Q_apply]
  simp [formB, Sec.form, Prob.sec, probTwo, Sec.var, Var.mat, f2bJet, f2bUK, mono,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

theorem gauss_formOne (d t : ℝ) {β : Fin 2 → ℝ} (h : β ∈ (formOne t).dom) :
    ((formOne t).gauss d (-1) β : ℂ) = f1aJet.gauss d β := by
  have h0 : 0 < ZPoly.eval f1aJet.U β := by rw [← det_formOne t]; exact h
  refine gauss_of d (det_formOne t β) h0 ?_
  rw [schur_one, ← det_one ((formOne t).Q β), det_formOne, eq_sub_iff_add_eq, sub_add, ← sub_div,
    sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff h0.ne']
  simp only [Q_apply]
  simp [formOne, Sec.form, Prob.sec, probOne, Sec.var, Var.mat, f1aJet, f1Split, ZPoly.ofN, mono,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

theorem gauss_formA (d t : ℝ) {β : Fin 5 → ℝ} (h : β ∈ (formA t).dom) :
    ((formA t).gauss d (-1) β : ℂ) = f2aJet.gauss d β := by
  have h0 : 0 < ZPoly.eval f2aJet.U β := by rw [← det_formA t]; exact h
  refine gauss_of d (det_formA t β) h0 ?_
  rw [schur_two, ← det_two, det_formA, eq_sub_iff_add_eq, sub_add, ← sub_div, sub_eq_iff_eq_add',
    ← sub_eq_iff_eq_add, eq_div_iff h0.ne']
  simp only [Q_apply]
  simp [formA, Sec.form, Prob.sec, probTwo, Sec.var, Var.mat, f2aJet, f2aU, f2aΦ, ZPoly.ofN, mono,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

theorem gauss_formB (d t : ℝ) {β : Fin 5 → ℝ} (h : β ∈ (formB t).dom) :
    ((formB t).gauss d (-1) β : ℂ) = f2bJet.gauss d β := by
  have h0 : 0 < ZPoly.eval f2bJet.U β := by rw [← det_formB t]; exact h
  refine gauss_of d (det_formB t β) h0 ?_
  rw [schur_two, ← det_two, det_formB, eq_sub_iff_add_eq, sub_add, ← sub_div, sub_eq_iff_eq_add',
    ← sub_eq_iff_eq_add, eq_div_iff h0.ne']
  simp only [Q_apply]
  simp [formB, Sec.form, Prob.sec, probTwo, Sec.var, Var.mat, f2bJet, f2bUK, f2bΦK, mono,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- Two sectors that differ by the squared mass of one variable. -/
theorem heavier_sec {N M L : ℕ} {v w : List Var} {q : Fin (N + M)} (t : ℝ)
    (h : ∀ h : Fin (N + M), (∀ i j : Fin (L + 1), (w.getD h ⟨0, 0, [], []⟩).mat i j =
      (v.getD h ⟨0, 0, [], []⟩).mat i j) ∧ (w.getD h ⟨0, 0, [], []⟩).a =
        (v.getD h ⟨0, 0, [], []⟩).a ∧ (w.getD h ⟨0, 0, [], []⟩).b =
          (v.getD h ⟨0, 0, [], []⟩).b + if h = q then 1 else 0) :
    ((⟨N, M, v⟩ : Sec).form L t).Heavier ((⟨N, M, w⟩ : Sec).form L t) q t := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · ext i j
    simp only [Sec.form, Sec.var, Matrix.of_apply]
    rw [(h k).1 i j]
  · simp only [Sec.form, Sec.var]
    rw [(h k).2.1, (h k).2.2]
    split_ifs <;> push_cast <;> ring

end QED.FourLoop.SetThree.Num

end
