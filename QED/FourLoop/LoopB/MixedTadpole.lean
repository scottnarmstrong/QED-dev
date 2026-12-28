/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Tadpoles
import Mathlib.Tactic.FinCases

/-!
# The label with one electron line and three lines of the closed loop

If only the lines `6, 7, 8, 9` of the family 0 have a power, a change of the momenta makes the
integral a product of four integrals over one momentum. The line `6` has the mass `1`, the three
others have the mass square `x`.

* `val_mixed`: **the value for all positive powers of the four lines**;
* `packVal_mixed`: the powers `3`: the value is `(Γ (3 - d / 2) / 2) ^ 4 * x ^ (3 * d / 2 - 9)`;
* `tendsto_mixed`: **the limit for `d → 4`** is `1 / (16 x ^ 3)`.
-/

@[expose] public section

open Matrix Set Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.GaussForm QED.DimReg.GaussCert QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.FourLoop.LoopB.Families

/-! ### The change of the momenta -/

/-- The form with the squares of the loop momenta and the constants `t i`. -/
def massSquares (L : ℕ) (t : Fin L → ℝ) : GaussForm L L :=
  ⟨fun i => single i.castSucc i.castSucc 1, t⟩

theorem gauss_massSquares (L : ℕ) (d s : ℝ) (t : Fin L → ℝ) {y : Fin L → ℝ} (hy : ∀ i, 0 < y i) :
    (massSquares L t).gauss d s y = ∏ i, (y i ^ (-d / 2) * Real.exp (-(t i * y i))) := by
  have hQ (i j : Fin (L + 1)) :
      (massSquares L t).Q y i j =
        ∑ h : Fin L, if h.castSucc = i ∧ h.castSucc = j then y h else 0 := by
    simp [GaussForm.Q, massSquares, Matrix.sum_apply, single_apply]
  have h1 : loopBlock ((massSquares L t).Q y) = diagonal y := by
    ext i j
    rw [loopBlock, submatrix_apply, hQ, diagonal_apply]
    split_ifs with h
    · subst h
      simp
    · refine Finset.sum_eq_zero fun a _ => ite_eq_right fun ha => h ?_
      exact (Fin.castSucc_injective _ ha.1).symm.trans (Fin.castSucc_injective _ ha.2)
  have h2 (i : Fin (L + 1)) : (massSquares L t).Q y i (Fin.last L) = 0 := by
    rw [hQ]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun ha => (Fin.castSucc_lt_last a).ne ha.2
  have h3 : schur ((massSquares L t).Q y) = 0 := by simp [schur, h2]
  rw [gauss, h1, h3, det_diagonal, mul_zero, sub_zero, Finset.prod_mul_distrib, ← Real.exp_sum,
    Real.finsetProd_rpow _ _ fun i _ => (hy i).le, Finset.sum_neg_distrib]
  simp [massSquares, mul_comm]

/-- One electron line and three lines of the closed loop in the family 0. -/
def mixedLines : List ℕ := [6, 7, 8, 9]

/-- The momenta of the four lines, and the external momentum. -/
def mixedMat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 1, 0, 1; 0, 0, 0, 1, 0; -1, 0, 0, 1, 0; 0, -1, 0, 1, 0; 0, 0, 0, 0, 1]

theorem mixedMat_line : ∀ (i : Fin 4) (a b : Fin 5),
    ((prob.sec 0).var (i + 6)).mat a b = 2 * (mixedMat i.castSucc a * mixedMat i.castSucc b) := by
  decide +kernel

theorem mixedMat_det :
    (mixedMat.submatrix (Fin.castSucc (n := 4)) Fin.castSucc).det = 1 := by
  decide +kernel

variable {d x : ℝ}

/-- The squares of the masses of the four lines. -/
def mixedMass (x : ℝ) : Fin 4 → ℝ := ![1, x, x, x]

theorem mixedMass_pos (hx : 0 < x) (i : Fin 4) : 0 < mixedMass x i := by
  fin_cases i <;> simp [mixedMass, hx]

/-- **The value of a label with positive powers of the lines `6, 7, 8, 9`** and no other powers: the
product of the values of the four lines. -/
theorem val_mixed (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) {n : Fin (prob.sec 0).K → ℤ}
    (hn : ∀ a : Fin (prob.sec 0).K, (a : ℕ) ∈ mixedLines → 1 ≤ n a)
    (hz : ∀ a : Fin (prob.sec 0).K, (a : ℕ) ∉ mixedLines → n a = 0) :
    prob.val d x 0 n = ((∏ i : Fin 4, tadVal d (mixedMass x i) (n ⟨i + 6, by
      have := i.2; change _ < 14; omega⟩) : ℝ) : ℂ) := by
  have hl : mixedLines.Nodup := by decide
  have hN : ∀ a ∈ mixedLines, a < (prob.sec 0).N := by decide
  have hv := isVal_pick (P := prob) (k := 0) h0 (valued hd hx 0) hx.le hl hN
    (by decide +kernel) (D := 1) (C := [[0, 1, -1, 0], [0, 1, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (n := n) fun b hb => (hz b hb).le
  let g : Fin 4 ↪ Fin (prob.sec 0).K := pick (prob.sec 0) mixedLines hl hN
  have hg (i : Fin 4) : g i = ⟨i + 6, by have := i.2; change _ < 14; omega⟩ := by
    fin_cases i <;> rfl
  have hg' (b : Fin (prob.sec 0).K) (hb : b ∉ range g) : n b = 0 :=
    hz b fun h => hb (mem_range_pick.2 h)
  have hgl (i : Fin 4) : ((g i : Fin _) : ℕ) ∈ mixedLines := mem_range_pick.1 ⟨i, rfl⟩
  have h1 : HasVal (((prob.sec 0).form 4 x).dens g d (prob.sq x) n 0) (prob.val d x 0 n) :=
    hv 0 ⟨fun i => (hn _ (hgl i)).trans_eq (by simp; rfl), fun b hb => by simpa using hg' b hb⟩
  let M : Matrix (Fin 5) (Fin 5) ℝ := mixedMat.map (Int.cast : ℤ → ℝ)
  have hM (i : Fin 4) : ((prob.sec 0).form 4 x).B (g i) =
      Mᵀ * (massSquares 4 (mixedMass x)).B ((Function.Embedding.refl (Fin 4)) i) * M := by
    ext a b
    have h2 := congrArg (Int.cast (R := ℝ)) (mixedMat_line i a b)
    push_cast at h2
    rw [Sec.form_apply, hg]
    simp only [h2, massSquares, Function.Embedding.refl_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single i.castSucc (fun c _ hc => by
      rw [mul_single_apply_of_ne _ _ _ _ _ hc, zero_mul]) (by simp), mul_single_apply_same]
    simp [M]
  have key (y : Fin 4 → ℝ) (hy : ∀ i, 0 < y i) :
      ((prob.sec 0).form 4 x).gauss d (prob.sq x) (mellinZeroExtend g y) =
        ∏ i, (y i ^ (-d / 2) * Real.exp (-(mixedMass x i * y i))) := by
    rw [gauss_eq_of_lines (M := M) (E' := massSquares 4 (mixedMass x))
      (g' := Function.Embedding.refl _) ?_ ?_ ?_
      ?_ hM ?_ h0 y, ← gauss_massSquares 4 d (prob.sq x) (mixedMass x) hy]
    · congr 1
      funext i
      exact mellinZeroExtend_apply (Function.Embedding.refl _) y i
    · intro j
      fin_cases j <;> simp [M, mixedMat]
    · simp [M, mixedMat]
    · have h2 := congrArg (Int.castRingHom ℝ) mixedMat_det
      rw [RingHom.map_det] at h2
      have h3 : loopBlock M = (Int.castRingHom ℝ).mapMatrix
          (mixedMat.submatrix (Fin.castSucc (n := 4)) Fin.castSucc) := rfl
      rw [h3, h2]
      simp
    · intro i
      ext a b
      simp only [massSquares, transpose_apply, single_apply, and_comm]
    · intro i
      rw [Sec.form_m, hg]
      fin_cases i <;> simp [massSquares, mixedMass, prob, Prob.sec, sec0, Sec.var]
  have h2 : HasVal (fun y : Fin 4 → ℝ => ∏ i, ((Complex.Gamma (n (g i)))⁻¹ *
      ((y i ^ ((n (g i) - 1 : ℤ) + -d / 2) * Real.exp (-(mixedMass x i * y i)) : ℝ) : ℂ)))
      (∏ i, ((Complex.Gamma (n (g i)))⁻¹ *
        (expVal (mixedMass x i) ((n (g i) - 1 : ℤ) + -d / 2) : ℂ))) :=
    hasVal_prod (f := fun i r => (Complex.Gamma (n (g i)))⁻¹ *
      ((r ^ ((n (g i) - 1 : ℤ) + -d / 2) * Real.exp (-(mixedMass x i * r)) : ℝ) : ℂ)) fun i =>
      (hasVal_rpow_exp (mixedMass_pos hx i).le fun z hz => irr_half hd (z - (n (g i) - 1)) (by
        push_cast at hz ⊢; linarith)).const_mul _
  rw [h1.unique (h2.congr fun y hy => ?_)]
  · rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [expVal, ite_eq_right (mixedMass_pos hx i).ne', ← hg, tadVal]
    rw [show ((n (g i) - 1 : ℤ) : ℝ) + -d / 2 + 1 = n (g i) - d / 2 by push_cast; ring]
    rw [Complex.ofReal_div, ← Complex.Gamma_ofReal (n (g i)), Complex.ofReal_intCast]
    exact inv_mul_eq_div _ _
  · have hy' := mem_orth.1 hy
    rw [dens, Splits.insPow_zero, key y hy', Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_add (hy' i), Real.rpow_intCast]
    simp
    ring

/-! ### The powers 3 -/

/-- The label of the family 0 with the power `3` for the lines `6, 7, 8, 9`. -/
def mixedLab : ℕ := 0x66669999666666

theorem mixedLab_sec : mixedLab / 16 ^ 14 = ((0 : Fin 8) : ℕ) := by decide +kernel

theorem mixedLab_on : ∀ a < 14, a ∈ mixedLines → (dgt mixedLab a : ℤ) - 6 = 3 := by decide +kernel

theorem mixedLab_off : ∀ a < 14, a ∉ mixedLines → (dgt mixedLab a : ℤ) - 6 = 0 := by
  decide +kernel

theorem tadVal_three {t : ℝ} (ht : 0 < t) :
    tadVal d t 3 = t ^ (d / 2 - 3) * (Real.Gamma (3 - d / 2) / 2) := by
  have h2 : Real.Gamma ((3 : ℤ) : ℝ) = 2 := by
    have h := Real.Gamma_nat_eq_factorial 2
    norm_num [Nat.factorial] at h ⊢
  have h3 : (1 / t) ^ (((3 : ℤ) : ℝ) - d / 2) = t ^ (d / 2 - 3) := by
    rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    congr 1
    push_cast
    ring
  rw [tadVal, h2, h3, mul_div_assoc]
  push_cast
  rfl

/-- **The value of the label `mixedLab`**. -/
theorem packVal_mixed (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) : prob.packVal 14 d x mixedLab =
    (((Real.Gamma (3 - d / 2) / 2) ^ 4 * x ^ (3 * d / 2 - 9) : ℝ) : ℂ) := by
  have hK (a : Fin (prob.sec 0).K) : (a : ℕ) < 14 := a.2
  rw [Prob.packVal_eq (card_eq 0) mixedLab_sec]
  refine (val_mixed hd h0 hx (fun a ha => ?_) fun a ha => ?_).trans (congrArg _ ?_)
  · rw [idx, mixedLab_on a (hK a) ha]
    norm_num
  · rw [idx, mixedLab_off a (hK a) ha]
  · have h1 (i : Fin 4) : tadVal d (mixedMass x i) (idx (prob.sec 0).K mixedLab ⟨i + 6, by
        have := i.2; change _ < 14; omega⟩) = tadVal d (mixedMass x i) 3 := by
      rw [idx]
      exact congrArg _ (mixedLab_on _ (by have := i.2; simp only; omega)
        (by fin_cases i <;> decide))
    refine (Finset.prod_congr rfl fun i _ => (h1 i).trans
      (tadVal_three (mixedMass_pos hx i))).trans ?_
    have h4 : x ^ (3 * d / 2 - 9) = x ^ (d / 2 - 3) * x ^ (d / 2 - 3) * x ^ (d / 2 - 3) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      ring
    rw [Fin.prod_univ_four, h4]
    simp only [mixedMass, cons_val_zero, cons_val_one, cons_val, Real.one_rpow]
    ring

/-- **The limit for `d → 4`**, uniformly near each mass. -/
theorem tendsto_mixed {x₀ : ℝ} (h : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ => (prob.packVal 14 p.1 p.2 mixedLab).re)
      (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 (1 / (16 * x₀ ^ 3))) := by
  have h1 : Tendsto (fun p : ℝ × ℝ => vacFac p.1 * p.2 ^ (3 * p.1 / 2 - 9))
      (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 (vacFac 4 * x₀ ^ (3 * (4 : ℝ) / 2 - 9))) :=
    (hasDerivAt_vacFac.continuousAt.tendsto.comp tendsto_fst_four).mul
      (tendsto_snd.rpow (((tendsto_fst_four.const_mul 3).div_const 2).sub_const 9) (.inl h.ne'))
  have h2 : vacFac 4 * x₀ ^ (3 * (4 : ℝ) / 2 - 9) = 1 / (16 * x₀ ^ 3) := by
    rw [vacFac_four, show 3 * (4 : ℝ) / 2 - 9 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h.le,
      Real.rpow_natCast]
    field_simp
  rw [← h2]
  refine h1.congr' ?_
  filter_upwards [SetThree.Num.toFour_dims.prod_mk (lt_mem_nhds h)] with p hp
  have hi : Irr p.1 := fun z h => hp.1.2.2 ⟨z, by exact_mod_cast h.symm⟩
  rw [packVal_mixed hi (zero_lt_four.trans hp.1.1) hp.2, Complex.ofReal_re, vacFac]

end QED.FourLoop.LoopB.Families

end
