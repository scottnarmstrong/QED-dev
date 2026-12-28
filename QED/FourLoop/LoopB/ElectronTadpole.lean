/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MixedTadpole
import Mathlib.Tactic.FinCases

/-!
# The label with three electron lines and one line of the closed loop

If only the lines `4, 5, 6, 7` of the family 0 have a power, a change of the momenta makes the
integral a product of four integrals over one momentum. The lines `4, 5, 6` have the mass `1`, the
line `7` has the mass square `x`.

* `val_electron`: **the value for all positive powers of the four lines**;
* `packVal_electron`: the powers `3`: the value is `(Γ (3 - d / 2) / 2) ^ 4 * x ^ (d / 2 - 3)`;
* `tendsto_electron`: **the limit for `d → 4`** is `1 / (16 x)`, uniformly near each mass;
  `tendsto_electron_dim` is the limit at a fixed mass, in the form `c / x ^ 1` with `c = 1 / 16`.
-/

@[expose] public section

open Matrix Set Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.GaussForm QED.DimReg.GaussCert QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.FourLoop.LoopB.Families

/-! ### The change of the momenta -/

/-- Three electron lines and one line of the closed loop in the family 0. -/
def electronLines : List ℕ := [4, 5, 6, 7]

/-- The momenta of the four lines, and the external momentum. -/
def electronMat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 1; 0, 1, 0, 0, 1; 0, 0, 1, 0, 1; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

theorem electronMat_line : ∀ (i : Fin 4) (a b : Fin 5), ((prob.sec 0).var (i + 4)).mat a b =
    2 * (electronMat i.castSucc a * electronMat i.castSucc b) := by
  decide +kernel

theorem electronMat_det :
    (electronMat.submatrix (Fin.castSucc (n := 4)) Fin.castSucc).det = 1 := by
  decide +kernel

variable {d x : ℝ}

/-- The squares of the masses of the four lines. -/
def electronMass (x : ℝ) : Fin 4 → ℝ := ![1, 1, 1, x]

theorem electronMass_pos (hx : 0 < x) (i : Fin 4) : 0 < electronMass x i := by
  fin_cases i <;> simp [electronMass, hx]

/-- **The value of a label with positive powers of the lines `4, 5, 6, 7`** and no other powers: the
product of the values of the four lines. -/
theorem val_electron (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) {n : Fin (prob.sec 0).K → ℤ}
    (hn : ∀ a : Fin (prob.sec 0).K, (a : ℕ) ∈ electronLines → 1 ≤ n a)
    (hz : ∀ a : Fin (prob.sec 0).K, (a : ℕ) ∉ electronLines → n a = 0) :
    prob.val d x 0 n = ((∏ i : Fin 4, tadVal d (electronMass x i) (n ⟨i + 4, by
      have := i.2; change _ < 14; omega⟩) : ℝ) : ℂ) := by
  have hl : electronLines.Nodup := by decide
  have hN : ∀ a ∈ electronLines, a < (prob.sec 0).N := by decide
  have hv := isVal_pick (P := prob) (k := 0) h0 (valued hd hx 0) hx.le hl hN
    (by decide +kernel) (D := 1) (C := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    (by decide +kernel) (n := n) fun b hb => (hz b hb).le
  let g : Fin 4 ↪ Fin (prob.sec 0).K := pick (prob.sec 0) electronLines hl hN
  have hg (i : Fin 4) : g i = ⟨i + 4, by have := i.2; change _ < 14; omega⟩ := by
    fin_cases i <;> rfl
  have hg' (b : Fin (prob.sec 0).K) (hb : b ∉ range g) : n b = 0 :=
    hz b fun h => hb (mem_range_pick.2 h)
  have hgl (i : Fin 4) : ((g i : Fin _) : ℕ) ∈ electronLines := mem_range_pick.1 ⟨i, rfl⟩
  have h1 : HasVal (((prob.sec 0).form 4 x).dens g d (prob.sq x) n 0) (prob.val d x 0 n) :=
    hv 0 ⟨fun i => (hn _ (hgl i)).trans_eq (by simp; rfl), fun b hb => by simpa using hg' b hb⟩
  let M : Matrix (Fin 5) (Fin 5) ℝ := electronMat.map (Int.cast : ℤ → ℝ)
  have hM (i : Fin 4) : ((prob.sec 0).form 4 x).B (g i) =
      Mᵀ * (massSquares 4 (electronMass x)).B ((Function.Embedding.refl (Fin 4)) i) * M := by
    ext a b
    have h2 := congrArg (Int.cast (R := ℝ)) (electronMat_line i a b)
    push_cast at h2
    rw [Sec.form_apply, hg]
    simp only [h2, massSquares, Function.Embedding.refl_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single i.castSucc (fun c _ hc => by
      rw [mul_single_apply_of_ne _ _ _ _ _ hc, zero_mul]) (by simp), mul_single_apply_same]
    simp [M]
  have key (y : Fin 4 → ℝ) (hy : ∀ i, 0 < y i) :
      ((prob.sec 0).form 4 x).gauss d (prob.sq x) (mellinZeroExtend g y) =
        ∏ i, (y i ^ (-d / 2) * Real.exp (-(electronMass x i * y i))) := by
    rw [gauss_eq_of_lines (M := M) (E' := massSquares 4 (electronMass x))
      (g' := Function.Embedding.refl _) ?_ ?_ ?_
      ?_ hM ?_ h0 y, ← gauss_massSquares 4 d (prob.sq x) (electronMass x) hy]
    · congr 1
      funext i
      exact mellinZeroExtend_apply (Function.Embedding.refl _) y i
    · intro j
      fin_cases j <;> simp [M, electronMat]
    · simp [M, electronMat]
    · have h2 := congrArg (Int.castRingHom ℝ) electronMat_det
      rw [RingHom.map_det] at h2
      have h3 : loopBlock M = (Int.castRingHom ℝ).mapMatrix
          (electronMat.submatrix (Fin.castSucc (n := 4)) Fin.castSucc) := rfl
      rw [h3, h2]
      simp
    · intro i
      ext a b
      simp only [massSquares, transpose_apply, single_apply, and_comm]
    · intro i
      rw [Sec.form_m, hg]
      fin_cases i <;> simp [massSquares, electronMass, prob, Prob.sec, sec0, Sec.var]
  have h2 : HasVal (fun y : Fin 4 → ℝ => ∏ i, ((Complex.Gamma (n (g i)))⁻¹ *
      ((y i ^ ((n (g i) - 1 : ℤ) + -d / 2) * Real.exp (-(electronMass x i * y i)) : ℝ) : ℂ)))
      (∏ i, ((Complex.Gamma (n (g i)))⁻¹ *
        (expVal (electronMass x i) ((n (g i) - 1 : ℤ) + -d / 2) : ℂ))) :=
    hasVal_prod (f := fun i r => (Complex.Gamma (n (g i)))⁻¹ *
      ((r ^ ((n (g i) - 1 : ℤ) + -d / 2) * Real.exp (-(electronMass x i * r)) : ℝ) : ℂ)) fun i =>
      (hasVal_rpow_exp (electronMass_pos hx i).le fun z hz => irr_half hd (z - (n (g i) - 1)) (by
        push_cast at hz ⊢; linarith)).const_mul _
  rw [h1.unique (h2.congr fun y hy => ?_)]
  · rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [expVal, ite_eq_right (electronMass_pos hx i).ne', ← hg, tadVal]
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

/-- The label of the family 0 with the power `3` for the lines `4, 5, 6, 7`. -/
def electronLab : ℕ := 0x66666699996666

theorem electronLab_sec : electronLab / 16 ^ 14 = ((0 : Fin 8) : ℕ) := by decide +kernel

theorem electronLab_on : ∀ a < 14, a ∈ electronLines → (dgt electronLab a : ℤ) - 6 = 3 := by
  decide +kernel

theorem electronLab_off : ∀ a < 14, a ∉ electronLines → (dgt electronLab a : ℤ) - 6 = 0 := by
  decide +kernel

/-- **The value of the label `electronLab`**. -/
theorem packVal_electron (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) : prob.packVal 14 d x electronLab =
    (((Real.Gamma (3 - d / 2) / 2) ^ 4 * x ^ (d / 2 - 3) : ℝ) : ℂ) := by
  have hK (a : Fin (prob.sec 0).K) : (a : ℕ) < 14 := a.2
  rw [Prob.packVal_eq (card_eq 0) electronLab_sec]
  refine (val_electron hd h0 hx (fun a ha => ?_) fun a ha => ?_).trans (congrArg _ ?_)
  · rw [idx, electronLab_on a (hK a) ha]
    norm_num
  · rw [idx, electronLab_off a (hK a) ha]
  · have h1 (i : Fin 4) : tadVal d (electronMass x i) (idx (prob.sec 0).K electronLab ⟨i + 4, by
        have := i.2; change _ < 14; omega⟩) = tadVal d (electronMass x i) 3 := by
      rw [idx]
      exact congrArg _ (electronLab_on _ (by have := i.2; simp only; omega)
        (by fin_cases i <;> decide))
    refine (Finset.prod_congr rfl fun i _ => (h1 i).trans
      (tadVal_three (electronMass_pos hx i))).trans ?_
    rw [Fin.prod_univ_four]
    simp only [electronMass, cons_val_zero, cons_val_one, cons_val, Real.one_rpow]
    ring

/-- **The limit for `d → 4`**, uniformly near each mass. -/
theorem tendsto_electron {x₀ : ℝ} (h : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ => (prob.packVal 14 p.1 p.2 electronLab).re)
      (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 (1 / (16 * x₀))) := by
  have h1 : Tendsto (fun p : ℝ × ℝ => vacFac p.1 * p.2 ^ (p.1 / 2 - 3))
      (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 (vacFac 4 * x₀ ^ ((4 : ℝ) / 2 - 3))) :=
    (hasDerivAt_vacFac.continuousAt.tendsto.comp tendsto_fst_four).mul
      (tendsto_snd.rpow ((tendsto_fst_four.div_const 2).sub_const 3) (.inl h.ne'))
  have h2 : vacFac 4 * x₀ ^ ((4 : ℝ) / 2 - 3) = 1 / (16 * x₀) := by
    rw [vacFac_four, show (4 : ℝ) / 2 - 3 = -1 by norm_num, Real.rpow_neg_one, one_div_mul_eq_div,
      inv_eq_one_div, div_div, mul_comm x₀]
  rw [← h2]
  refine h1.congr' ?_
  filter_upwards [SetThree.Num.toFour_dims.prod_mk (lt_mem_nhds h)] with p hp
  rw [packVal_electron (fun z h => hp.1.2.2 ⟨z, by exact_mod_cast h.symm⟩)
    (zero_lt_four.trans hp.1.1) hp.2, Complex.ofReal_re, vacFac]

/-- **The limit for `d → 4` at a fixed mass**, as a constant times a power of the mass. -/
theorem tendsto_electron_dim (x : ℝ) (hx : 0 < x) :
    Tendsto (fun d : ℝ => (prob.packVal 14 d x electronLab).re) SetThree.Num.toFour
      (𝓝 (1 / 16 / x ^ 1)) := by
  have h1 : Tendsto (fun d : ℝ => (d, x)) SetThree.Num.toFour (SetThree.Num.toFour ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  have h2 := (tendsto_electron hx).comp h1
  exact h2.trans (le_of_eq (by rw [pow_one, div_div]))

end QED.FourLoop.LoopB.Families

end
