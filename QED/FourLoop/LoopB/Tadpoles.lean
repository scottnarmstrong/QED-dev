/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Perm
public import QED.DimReg.GaussTadpoleMass
public import QED.FourLoop.LoopB.Relations
public import QED.FourLoop.SetThree.Num.Statement
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.FinCases

/-!
# The labels with the four lines of the closed loop

If only the four lines of the closed loop of the family 0 have a power, then a change of the momenta
makes the integral a product of four integrals over one momentum. `x` is the square of the mass in
the closed loop.

* `hasVal_prod`: the value of a product of functions of one parameter each;
* `val_loop`: **the value for all positive powers of the four lines**;
* `packVal_vac`: the powers `3`: the value is `(Γ (3 - d / 2) / 2) ^ 4 * x ^ (2 * d - 12)`;
* `tendsto_vac`: **the limit for `d → 4`** is `1 / (16 x ^ 4)`;
* `tendsto_vac_slope`: **the next order in `d - 4`** is `(2 γ + 2 log x) / (16 x ^ 4)`, with the
  constant `γ` of Euler and Mascheroni.
-/

@[expose] public section

open Matrix Set Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.GaussForm QED.DimReg.GaussCert QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.FourLoop.LoopB.Families

/-! ### Products of functions of one parameter -/

/-- **The value of a product** of functions of one parameter each. -/
theorem hasVal_prod : ∀ {n : ℕ} {f : Fin n → ℝ → ℂ} {v : Fin n → ℂ},
    (∀ i, HasVal (fun z : Fin 1 → ℝ => f i (z 0)) (v i)) →
      HasVal (fun z : Fin n → ℝ => ∏ i, f i (z i)) (∏ i, v i)
  | 0, f, v, _ => by
    have h : MeasureTheory.IntegrableOn (fun _ : Fin 0 → ℝ => (1 : ℂ)) (orth (Fin 0)) := by
      simp [MeasureTheory.IntegrableOn]
    have h1 : orth (Fin 0) = univ := eq_univ_of_forall fun x => mem_orth.2 fun i => i.elim0
    have h2 := HasVal.of_integrableOn h
    rw [h1, MeasureTheory.Measure.restrict_univ, MeasureTheory.volume_pi,
      MeasureTheory.Measure.pi_of_empty _ (default : Fin 0 → ℝ), MeasureTheory.integral_dirac] at h2
    simpa only [Finset.univ_eq_empty, Finset.prod_empty] using h2
  | n + 1, f, v, h => by
    have h1 := ((hasVal_prod fun i : Fin n => h i.castSucc).prod (h (Fin.last n))).comp_equiv
      (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
    rw [Fin.prod_univ_castSucc]
    refine h1.congr fun x _ => ?_
    rw [Fin.prod_univ_castSucc]
    rfl

/-! ### The change of the momenta -/

/-- The form with the squares of the loop momenta and the constant `t`. -/
def squares (L : ℕ) (t : ℝ) : GaussForm L L := ⟨fun i => single i.castSucc i.castSucc 1, fun _ => t⟩

theorem gauss_squares (L : ℕ) (d s t : ℝ) {y : Fin L → ℝ} (hy : ∀ i, 0 < y i) :
    (squares L t).gauss d s y = ∏ i, (y i ^ (-d / 2) * Real.exp (-(t * y i))) := by
  have hQ (i j : Fin (L + 1)) :
      (squares L t).Q y i j = ∑ h : Fin L, if h.castSucc = i ∧ h.castSucc = j then y h else 0 := by
    simp [GaussForm.Q, squares, Matrix.sum_apply, single_apply]
  have h1 : loopBlock ((squares L t).Q y) = diagonal y := by
    ext i j
    rw [loopBlock, submatrix_apply, hQ, diagonal_apply]
    split_ifs with h
    · subst h
      simp
    · refine Finset.sum_eq_zero fun a _ => ite_eq_right fun ha => h ?_
      exact (Fin.castSucc_injective _ ha.1).symm.trans (Fin.castSucc_injective _ ha.2)
  have h2 (i : Fin (L + 1)) : (squares L t).Q y i (Fin.last L) = 0 := by
    rw [hQ]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun ha => (Fin.castSucc_lt_last a).ne ha.2
  have h3 : schur ((squares L t).Q y) = 0 := by simp [schur, h2]
  rw [gauss, h1, h3, det_diagonal, mul_zero, sub_zero, Finset.prod_mul_distrib, ← Real.exp_sum,
    Real.finsetProd_rpow _ _ fun i _ => (hy i).le, Finset.sum_neg_distrib]
  simp [squares, mul_comm]

/-- The four lines of the closed loop in the family 0. -/
def loopLines : List ℕ := [7, 8, 9, 10]

/-- The momenta of the four lines, and the external momentum. -/
def loopMat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 1, 0; -1, 0, 0, 1, 0; 0, -1, 0, 1, 0; 0, 0, -1, 1, 0; 0, 0, 0, 0, 1]

theorem loopMat_line : ∀ (i : Fin 4) (a b : Fin 5),
    ((prob.sec 0).var (i + 7)).mat a b = 2 * (loopMat i.castSucc a * loopMat i.castSucc b) := by
  decide +kernel

theorem loopMat_det : (loopMat.submatrix (Fin.castSucc (n := 4)) Fin.castSucc).det = 1 := by
  decide +kernel

variable {d x : ℝ}

/-- The value of one line with the mass square `x` and the power `a`. -/
noncomputable def tadVal (d x : ℝ) (a : ℤ) : ℝ :=
  (1 / x) ^ (a - d / 2) * Real.Gamma (a - d / 2) / Real.Gamma a

/-- **The value of a label with positive powers of the four lines of the closed loop** and no other
powers: the product of the values of the four lines. -/
theorem val_loop (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) {n : Fin (prob.sec 0).K → ℤ}
    (hn : ∀ a : Fin (prob.sec 0).K, (a : ℕ) ∈ loopLines → 1 ≤ n a)
    (hz : ∀ a : Fin (prob.sec 0).K, (a : ℕ) ∉ loopLines → n a = 0) :
    prob.val d x 0 n = ((∏ i : Fin 4, tadVal d x (n ⟨i + 7, by
      have := i.2; change _ < 14; omega⟩) : ℝ) : ℂ) := by
  have hl : loopLines.Nodup := by decide
  have hN : ∀ a ∈ loopLines, a < (prob.sec 0).N := by decide
  have hv := isVal_pick (P := prob) (k := 0) h0 (valued hd hx 0) hx.le hl hN
    (by decide +kernel) (D := 1) (C := [[1, -1, 0, 0], [1, 0, -1, 0], [1, 0, 0, -1], [1, 0, 0, 0]])
    (by decide +kernel) (n := n) fun b hb => (hz b hb).le
  let g : Fin 4 ↪ Fin (prob.sec 0).K := pick (prob.sec 0) loopLines hl hN
  have hg (i : Fin 4) : g i = ⟨i + 7, by have := i.2; change _ < 14; omega⟩ := by
    fin_cases i <;> rfl
  have hg' (b : Fin (prob.sec 0).K) (hb : b ∉ range g) : n b = 0 :=
    hz b fun h => hb (mem_range_pick.2 h)
  have hgl (i : Fin 4) : ((g i : Fin _) : ℕ) ∈ loopLines := mem_range_pick.1 ⟨i, rfl⟩
  have h1 : HasVal (((prob.sec 0).form 4 x).dens g d (prob.sq x) n 0) (prob.val d x 0 n) :=
    hv 0 ⟨fun i => (hn _ (hgl i)).trans_eq (by simp; rfl), fun b hb => by simpa using hg' b hb⟩
  let M : Matrix (Fin 5) (Fin 5) ℝ := loopMat.map (Int.cast : ℤ → ℝ)
  have hM (i : Fin 4) : ((prob.sec 0).form 4 x).B (g i) =
      Mᵀ * (squares 4 x).B ((Function.Embedding.refl (Fin 4)) i) * M := by
    ext a b
    have h2 := congrArg (Int.cast (R := ℝ)) (loopMat_line i a b)
    push_cast at h2
    rw [Sec.form_apply, hg]
    simp only [h2, squares, Function.Embedding.refl_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single i.castSucc (fun c _ hc => by
      rw [mul_single_apply_of_ne _ _ _ _ _ hc, zero_mul]) (by simp), mul_single_apply_same]
    simp [M]
  have key (y : Fin 4 → ℝ) (hy : ∀ i, 0 < y i) :
      ((prob.sec 0).form 4 x).gauss d (prob.sq x) (mellinZeroExtend g y) =
        ∏ i, (y i ^ (-d / 2) * Real.exp (-(x * y i))) := by
    rw [gauss_eq_of_lines (M := M) (E' := squares 4 x) (g' := Function.Embedding.refl _) ?_ ?_ ?_
      ?_ hM ?_ h0 y, ← gauss_squares 4 d (prob.sq x) x hy]
    · congr 1
      funext i
      exact mellinZeroExtend_apply (Function.Embedding.refl _) y i
    · intro j
      fin_cases j <;> simp [M, loopMat]
    · simp [M, loopMat]
    · have h2 := congrArg (Int.castRingHom ℝ) loopMat_det
      rw [RingHom.map_det] at h2
      have h3 : loopBlock M = (Int.castRingHom ℝ).mapMatrix
          (loopMat.submatrix (Fin.castSucc (n := 4)) Fin.castSucc) := rfl
      rw [h3, h2]
      simp
    · intro i
      ext a b
      simp only [squares, transpose_apply, single_apply, and_comm]
    · intro i
      rw [Sec.form_m, hg]
      fin_cases i <;> simp [squares, prob, Prob.sec, sec0, Sec.var]
  have h2 : HasVal (fun y : Fin 4 → ℝ => ∏ i, ((Complex.Gamma (n (g i)))⁻¹ *
      ((y i ^ ((n (g i) - 1 : ℤ) + -d / 2) * Real.exp (-(x * y i)) : ℝ) : ℂ)))
      (∏ i, ((Complex.Gamma (n (g i)))⁻¹ * (expVal x ((n (g i) - 1 : ℤ) + -d / 2) : ℂ))) :=
    hasVal_prod (f := fun i r => (Complex.Gamma (n (g i)))⁻¹ *
      ((r ^ ((n (g i) - 1 : ℤ) + -d / 2) * Real.exp (-(x * r)) : ℝ) : ℂ)) fun i =>
      (hasVal_rpow_exp hx.le fun z hz => irr_half hd (z - (n (g i) - 1)) (by
        push_cast at hz ⊢; linarith)).const_mul _
  rw [h1.unique (h2.congr fun y hy => ?_)]
  · rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [expVal, ite_eq_right hx.ne', ← hg, tadVal]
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

/-- The label of the family 0 with the power `3` for the four lines of the closed loop. -/
def vacLab : ℕ := 0x66699996666666

theorem vacLab_sec : vacLab / 16 ^ 14 = ((0 : Fin 8) : ℕ) := by decide +kernel

theorem vacLab_on : ∀ a < 14, a ∈ loopLines → (dgt vacLab a : ℤ) - 6 = 3 := by decide +kernel

theorem vacLab_off : ∀ a < 14, a ∉ loopLines → (dgt vacLab a : ℤ) - 6 = 0 := by decide +kernel

/-- **The value of the label `vacLab`**: the fourth power of the integral over one momentum. -/
theorem packVal_vac (hd : Irr d) (h0 : 0 < d) (hx : 0 < x) : prob.packVal 14 d x vacLab =
    (((Real.Gamma (3 - d / 2) / 2) ^ 4 * x ^ (2 * d - 12) : ℝ) : ℂ) := by
  have hK (a : Fin (prob.sec 0).K) : (a : ℕ) < 14 := a.2
  rw [Prob.packVal_eq (card_eq 0) vacLab_sec]
  refine (val_loop hd h0 hx (fun a ha => ?_) fun a ha => ?_).trans (congrArg _ ?_)
  · rw [idx, vacLab_on a (hK a) ha]
    norm_num
  · rw [idx, vacLab_off a (hK a) ha]
  · have h1 (i : Fin 4) : tadVal d x (idx (prob.sec 0).K vacLab ⟨i + 7, by
        have := i.2; change _ < 14; omega⟩) = tadVal d x 3 := by
      rw [idx]
      exact congrArg _ (vacLab_on _ (by have := i.2; simp only; omega) (by fin_cases i <;> decide))
    have h2 : Real.Gamma ((3 : ℤ) : ℝ) = 2 := by
      have h := Real.Gamma_nat_eq_factorial 2
      norm_num [Nat.factorial] at h ⊢
    refine (Finset.prod_congr rfl fun i _ => h1 i).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, tadVal, h2]
    have h3 : (1 / x) ^ (((3 : ℤ) : ℝ) - d / 2) = x ^ (d / 2 - 3) := by
      rw [one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
      congr 1
      push_cast
      ring
    rw [h3, mul_div_assoc, mul_pow, ← Real.rpow_natCast (x ^ (d / 2 - 3)), ← Real.rpow_mul hx.le,
      mul_comm]
    push_cast
    congr 2
    ring

/-! ### The limit in four dimensions -/

/-- The factor that does not depend on the mass. -/
noncomputable def vacFac (d : ℝ) : ℝ := (Real.Gamma (3 - d / 2) / 2) ^ 4

theorem vacFac_four : vacFac 4 = 1 / 16 := by
  rw [vacFac, show (3 : ℝ) - 4 / 2 = 1 by norm_num, Real.Gamma_one]
  norm_num

/-- The derivative in the dimension at `d = 4`. -/
theorem hasDerivAt_vacFac : HasDerivAt vacFac (Real.eulerMascheroniConstant / 8) 4 := by
  have h1 : HasDerivAt (fun d : ℝ => 3 - d / 2) (-(1 / 2)) 4 := by
    simpa using ((hasDerivAt_id (4 : ℝ)).div_const 2).const_sub 3
  have h2 : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) (3 - 4 / 2) := by
    rw [show (3 : ℝ) - 4 / 2 = 1 by norm_num]
    exact Real.hasDerivAt_Gamma_one
  refine (((h2.comp 4 h1).div_const 2).pow 4).congr_deriv ?_
  have h3 : Real.Gamma (3 - 4 / 2) = 1 := by
    rw [show (3 : ℝ) - 4 / 2 = 1 by norm_num, Real.Gamma_one]
  simp only [Function.comp_apply, h3]
  ring

/-- The value near `d = 4` through the dimensions, and near a mass. -/
theorem vac_eventually {x₀ : ℝ} (h : 0 < x₀) :
    ∀ᶠ p : ℝ × ℝ in SetThree.Num.toFour ×ˢ 𝓝 x₀, p.1 ≠ 4 ∧ 0 < p.2 ∧
      (prob.packVal 14 p.1 p.2 vacLab).re = vacFac p.1 * p.2 ^ (2 * p.1 - 12) := by
  filter_upwards [SetThree.Num.toFour_dims.prod_mk (lt_mem_nhds h)] with p hp
  refine ⟨hp.1.1.ne', hp.2, ?_⟩
  have hi : Irr p.1 := fun z h => hp.1.2.2 ⟨z, by exact_mod_cast h.symm⟩
  rw [packVal_vac hi (zero_lt_four.trans hp.1.1) hp.2, Complex.ofReal_re, vacFac]

theorem tendsto_fst_four {x₀ : ℝ} :
    Tendsto (fun p : ℝ × ℝ => p.1) (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 4) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

/-- **The limit for `d → 4`**, uniformly near each mass. -/
theorem tendsto_vac {x₀ : ℝ} (h : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ => (prob.packVal 14 p.1 p.2 vacLab).re)
      (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 (1 / (16 * x₀ ^ 4))) := by
  have h1 : Tendsto (fun p : ℝ × ℝ => vacFac p.1 * p.2 ^ (2 * p.1 - 12))
      (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 (vacFac 4 * x₀ ^ (2 * (4 : ℝ) - 12))) :=
    (hasDerivAt_vacFac.continuousAt.tendsto.comp tendsto_fst_four).mul
      (tendsto_snd.rpow ((tendsto_fst_four.const_mul 2).sub_const 12) (.inl h.ne'))
  have h2 : vacFac 4 * x₀ ^ (2 * (4 : ℝ) - 12) = 1 / (16 * x₀ ^ 4) := by
    rw [vacFac_four, show (2 : ℝ) * 4 - 12 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg h.le,
      Real.rpow_natCast]
    field_simp
  rw [← h2]
  exact h1.congr' ((vac_eventually h).mono fun p hp => hp.2.2.symm)

/-- **The next order in `d - 4`**, uniformly near each mass. -/
theorem tendsto_vac_slope {x₀ : ℝ} (h : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ =>
        ((prob.packVal 14 p.1 p.2 vacLab).re - 1 / (16 * p.2 ^ 4)) / (p.1 - 4))
      (SetThree.Num.toFour ×ˢ 𝓝 x₀)
      (𝓝 ((2 * Real.eulerMascheroniConstant + 2 * Real.log x₀) / (16 * x₀ ^ 4))) := by
  -- `f p` is the exponent, and both factors are continuous as difference quotients
  let f : ℝ × ℝ → ℝ := fun p => Real.log p.2 * (2 * (p.1 - 4))
  have hf : Tendsto f (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
    have := ((Real.continuousAt_log h.ne').tendsto.comp (tendsto_snd (f := SetThree.Num.toFour)
      (g := 𝓝 x₀))).mul ((tendsto_fst_four.sub_const 4).const_mul 2)
    simpa using this
  have h1 : Tendsto (fun p : ℝ × ℝ => dslope vacFac 4 p.1) (SetThree.Num.toFour ×ˢ 𝓝 x₀)
      (𝓝 (Real.eulerMascheroniConstant / 8)) := by
    have := (continuousAt_dslope_same.2 hasDerivAt_vacFac.differentiableAt).tendsto.comp
      (tendsto_fst_four (x₀ := x₀))
    rwa [dslope_same, hasDerivAt_vacFac.deriv] at this
  have h2 : Tendsto (fun p => dslope Real.exp 0 (f p)) (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 1) := by
    have := (continuousAt_dslope_same.2 (Real.differentiableAt_exp (x := 0))).tendsto.comp hf
    rwa [dslope_same, Real.deriv_exp, Real.exp_zero] at this
  have h3 : Tendsto (fun p => Real.exp (f p)) (SetThree.Num.toFour ×ˢ 𝓝 x₀) (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp hf
    rwa [Real.exp_zero] at this
  have h4 : Tendsto (fun p : ℝ × ℝ => (p.2 ^ 4)⁻¹ * (dslope vacFac 4 p.1 * Real.exp (f p) +
      1 / 16 * (Real.log p.2 * 2 * dslope Real.exp 0 (f p)))) (SetThree.Num.toFour ×ˢ 𝓝 x₀)
      (𝓝 ((x₀ ^ 4)⁻¹ * (Real.eulerMascheroniConstant / 8 * 1 +
        1 / 16 * (Real.log x₀ * 2 * 1)))) :=
    ((tendsto_snd.pow 4).inv₀ (pow_ne_zero 4 h.ne')).mul ((h1.mul h3).add
      ((((Real.continuousAt_log h.ne').tendsto.comp tendsto_snd).mul_const 2).mul h2
        |>.const_mul _))
  have h5 : (2 * Real.eulerMascheroniConstant + 2 * Real.log x₀) / (16 * x₀ ^ 4) =
      (x₀ ^ 4)⁻¹ * (Real.eulerMascheroniConstant / 8 * 1 + 1 / 16 * (Real.log x₀ * 2 * 1)) := by
    field_simp
    ring
  rw [h5]
  refine h4.congr' ((vac_eventually h).mono fun p hp => ?_)
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have h6 : p.1 - 4 ≠ 0 := sub_ne_zero.2 hp1
  have h7 : p.2 ^ (2 * p.1 - 12) = (p.2 ^ 4)⁻¹ * Real.exp (f p) := by
    rw [show 2 * p.1 - 12 = -((4 : ℕ) : ℝ) + 2 * (p.1 - 4) by push_cast; ring, Real.rpow_add hp2,
      Real.rpow_neg hp2.le, Real.rpow_natCast, Real.rpow_def_of_pos hp2]
  have h8 : (p.1 - 4) * dslope vacFac 4 p.1 = vacFac p.1 - 1 / 16 := by
    have := sub_smul_dslope vacFac 4 p.1
    rwa [smul_eq_mul, vacFac_four] at this
  have h9 : f p * dslope Real.exp 0 (f p) = Real.exp (f p) - 1 := by
    simpa using sub_smul_dslope Real.exp 0 (f p)
  change _ = ((prob.packVal 14 p.1 p.2 vacLab).re - 1 / (16 * p.2 ^ 4)) / (p.1 - 4)
  rw [hp3, h7, eq_div_iff h6]
  have h10 : f p = Real.log p.2 * (2 * (p.1 - 4)) := rfl
  have h11 : (1 : ℝ) / (16 * p.2 ^ 4) = (p.2 ^ 4)⁻¹ * (1 / 16) := by
    rw [one_div, mul_inv, mul_comm, one_div]
  rw [h11]
  linear_combination (p.2 ^ 4)⁻¹ * Real.exp (f p) * h8 + (p.2 ^ 4)⁻¹ * (1 / 16) * h9 -
    (p.2 ^ 4)⁻¹ * (1 / 16) * dslope Real.exp 0 (f p) * h10

end QED.FourLoop.LoopB.Families

end
