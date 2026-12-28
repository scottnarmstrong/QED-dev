/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Functions
public import QED.FourLoop.LoopA.LabelCheck
import QED.DimReg.GaussCert.LineSlope
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases

/-!
# The function which is a product of tadpoles

The label number 56 is the product of four integrals with one line each: the heavy photon, the
electron `p + k₁`, the line `k₂` and the line `k₃`, all with the power `3`. Its integral over the
parameters is computed for all `d` near `4`.

* `tendsto_tadpole`: **the limit for `d → 4` is `1 / (16 T)`**;
* `fn_tadpole`: the function number 56 is the constant `1 / 16`.
-/

public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.LoopA

/-! ### Four lines with one loop momentum each -/

/-- The vectors: the line `l` has the loop momentum `l`, the line `1` also the external one. -/
private def tadU (l : Fin 4) (i : Fin 5) : ℝ :=
  if (i : ℕ) = l ∨ (i : ℕ) = 4 ∧ l = 1 then 1 else 0

private theorem tadU_loop (l i : Fin 4) : tadU l i.castSucc = if i = l then 1 else 0 := by
  have h : (i : ℕ) ≠ 4 := by have := i.2; omega
  simp only [tadU, Fin.val_castSucc, h, false_and, or_false, Fin.ext_iff]

private theorem tadU_last (l : Fin 4) : tadU l (Fin.last 4) = if l = 1 then 1 else 0 := by
  have h : ¬ 4 = (l : ℕ) := by have := l.2; omega
  simp only [tadU, Fin.val_last, h, false_or, true_and]

variable {K : ℕ} {E : GaussForm 4 K} {g : Fin 4 ↪ Fin K}

private theorem tadQ_apply (hB : ∀ l, E.B (g l) = vecMulVec (tadU l) (tadU l)) (x : Fin 4 → ℝ)
    (i j : Fin 5) : E.Q (mellinZeroExtend g x) i j = ∑ l, x l * (tadU l i * tadU l j) := by
  rw [Q_extend, Matrix.sum_apply]
  exact sum_congr rfl fun l _ => by rw [hB, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]

/-- The integral over the loop momenta is a product. -/
private theorem tad_gauss (hB : ∀ l, E.B (g l) = vecMulVec (tadU l) (tadU l))
    (hm : ∀ l, E.m (g l) = if l = 0 then 0 else 1) (d : ℝ) {x : Fin 4 → ℝ} (hx : ∀ i, 0 < x i) :
    E.gauss d (-1) (mellinZeroExtend g x) =
      (∏ i, x i) ^ (-d / 2) * Real.exp (-(x 1 + x 2 + x 3)) := by
  have h1 : loopBlock (E.Q (mellinZeroExtend g x)) = diagonal x := by
    refine Matrix.ext fun i j => ?_
    change E.Q (mellinZeroExtend g x) i.castSucc j.castSucc = _
    rw [tadQ_apply hB, diagonal_apply]
    simp only [tadU_loop, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h, h]
    · rw [ite_eq_right h, ite_eq_right h]
  have h2 (i : Fin 4) : E.Q (mellinZeroExtend g x) i.castSucc (Fin.last 4) =
      if i = 1 then x 1 else 0 := by
    rw [tadQ_apply hB]
    simp only [tadU_loop, tadU_last, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have h3 : E.Q (mellinZeroExtend g x) (Fin.last 4) (Fin.last 4) = x 1 := by
    rw [tadQ_apply hB]
    simp only [tadU_last, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have h4 : (diagonal x)⁻¹ = diagonal fun i => (x i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hx i).ne')
  have h5 : schur (E.Q (mellinZeroExtend g x)) = 0 := by
    rw [schur, h1, h3, h4]
    simp only [h2, mulVec_diagonal, dotProduct]
    simp [(hx 1).ne']
  rw [gauss, h1, h5, det_diagonal, sum_extend_mul, mul_zero, sub_zero]
  simp only [hm, Fin.sum_univ_four]
  congr 3
  simp

/-! ### The label -/

/-- The lines of the tadpoles. -/
private theorem tadLines : linesOk (prob.sec 0).N [0, 4, 5, 8] = true := by decide +kernel

private abbrev tad : Fin 4 ↪ Fin (prob.sec 0).N := lineEmb tadLines

private theorem tad_isLabel : IsLabel prob 14 0 (label 56) tad := by
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> decide +kernel

private theorem tad_vec (l : Fin 4) : prob.vecs 0 (tad l) = tadU l := by
  have h : ∀ l : Fin 4, ∀ i < 5, ((prob.sec 0).var (tad l)).u.getD i 0 =
      if i = (l : ℕ) ∨ i = 4 ∧ l = 1 then 1 else 0 := by decide +kernel
  funext i
  change (((prob.sec 0).var (tad l)).u.getD i 0 : ℝ) = _
  rw [h l i i.2]
  change _ = if (i : ℕ) = l ∨ (i : ℕ) = 4 ∧ l = 1 then (1 : ℝ) else 0
  split <;> simp

private theorem tad_base : ∃ b, IsBase (loopPart (prob.vecs 0 ∘ tad)) b := by
  refine ⟨(id : Fin 4 → Fin 4), ?_⟩
  have h : (of fun k : Fin 4 => loopPart (prob.vecs 0 ∘ tad) k : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
    refine Matrix.ext fun i j => ?_
    change prob.vecs 0 (tad i) (j : Fin 4).castSucc = _
    rw [tad_vec, tadU_loop, one_apply]
    simp only [eq_comm]
  change (of fun k : Fin 4 => loopPart (prob.vecs 0 ∘ tad) k : Matrix (Fin 4) (Fin 4) ℝ).det ≠ 0
  rw [h, det_one]
  exact one_ne_zero

private theorem tad_massSum (x : Fin 4 → ℝ) : massSum prob 0 tad x = x 0 := by
  have h : ∀ l : Fin 4, ((prob.sec 0).var (tad l)).b = if l = 0 then 1 else 0 := by
    decide +kernel
  change ∑ l : Fin 4, (((prob.sec 0).var (tad l)).b : ℝ) * x l = _
  simp [h]

/-- **The integrand is a product.** -/
private theorem tad_dens (T d : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ orth (Fin 4)) :
    Real.exp (-(T * massSum prob 0 tad x)) * lineDens prob 0 tad (powers (label 56) tad) d x =
      ∏ i, x i ^ (3 - d / 2 - 1) * Real.exp (-((if i = 0 then T else 1) * x i)) := by
  have hx0 := mem_orth.1 hx
  have h1 : ∀ i : Fin 4, dgt (label 56) (tad i) = 9 := by decide +kernel
  have h2 (i : Fin 4) : powers (label 56) tad i = 3 := by
    rw [powers, h1 i]
    norm_num
  have hm : ∀ l : Fin 4, ((prob.sec 0).var (tad l)).a = if l = 0 then 0 else 1 := by
    decide +kernel
  have h3 : ((prob.sec 0).form prob.L 0).gauss d (-1)
      (mellinZeroExtend (tad.trans (prob.sec 0).lines) x) =
        (∏ i, x i) ^ (-d / 2) * Real.exp (-(x 1 + x 2 + x 3)) :=
    tad_gauss (E := (prob.sec 0).form 4 0) (g := tad.trans (prob.sec 0).lines)
      (fun l => ((Families.shell 0).shell.form_eq (t := 0) (tad l)).trans (by
        rw [← tad_vec l]; rfl))
      (fun l => by
        change (((prob.sec 0).var (tad l)).a : ℝ) + ((prob.sec 0).var (tad l)).b * 0 = _
        rw [hm l, mul_zero, add_zero]
        split <;> simp) d hx0
  rw [lineDens, h3, tad_massSum, ← Real.finsetProd_rpow _ _ fun i _ => (hx0 i).le,
    prod_mul_distrib, ← Real.exp_sum]
  have h4 : ∏ i, x i ^ (3 - d / 2 - 1) =
      (∏ i, x i ^ (powers (label 56) tad i - 1)) * ∏ i, x i ^ (-d / 2) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [h2, ← Real.rpow_add (hx0 i)]
    congr 1
    ring
  have h5 : ∑ i, -((if i = 0 then T else 1) * x i) = -(T * x 0) + -(x 1 + x 2 + x 3) := by
    rw [Fin.sum_univ_four]
    simp
    ring
  rw [h4, h5, Real.exp_add]
  ring

/-- The integral of the product. -/
private theorem tad_integral {T d : ℝ} (hT : 0 < T) (hd : d < 6) :
    IntegrableOn (fun x => Real.exp (-(T * massSum prob 0 tad x)) *
      lineDens prob 0 tad (powers (label 56) tad) d x) (orth (Fin 4)) ∧
    ∫ x in orth (Fin 4), Real.exp (-(T * massSum prob 0 tad x)) *
      lineDens prob 0 tad (powers (label 56) tad) d x =
        (1 / T) ^ (3 - d / 2) * Real.Gamma (3 - d / 2) ^ 4 := by
  have ha : 0 < 3 - d / 2 := by linarith
  have hc (i : Fin 4) : (0 : ℝ) < if i = 0 then T else 1 := by split <;> [exact hT; exact one_pos]
  have hO : MeasurableSet (orth (Fin 4)) := measurableSet_orth
  have hv : (volume : Measure (Fin 4 → ℝ)).restrict (orth (Fin 4)) =
      Measure.pi fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Ioi 0) := by
    rw [orth, volume_pi, Measure.restrict_pi_pi]
  have h1 (i : Fin 4) : Integrable (fun y : ℝ => y ^ (3 - d / 2 - 1) *
      Real.exp (-((if i = 0 then T else 1) * y))) ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3 - d / 2 - 1) (p := 1)
      (by linarith) one_pos (hc i)
    simp only [Real.rpow_one, neg_mul] at h
    exact h
  constructor
  · refine IntegrableOn.congr_fun ?_ (fun x hx => (tad_dens T d hx).symm) hO
    rw [IntegrableOn, hv]
    exact Integrable.fintype_prod h1
  · rw [setIntegral_congr_fun hO fun x hx => tad_dens T d hx, hv]
    refine (integral_fintype_prod_eq_prod (fun (i : Fin 4) (y : ℝ) => y ^ (3 - d / 2 - 1) *
      Real.exp (-((if i = 0 then T else 1) * y)))).trans ?_
    simp only [Real.integral_rpow_mul_exp_neg_mul_Ioi ha (hc _), Fin.prod_univ_four]
    simp
    ring

/-- **The limit of the label** number 56. -/
theorem tendsto_tadpole {T : ℝ} (hT : 0 < T) :
    Tendsto (fun d => (lab d T (label 56)).re) toFour (𝓝 (1 / (16 * T))) := by
  have h1 : labFac (label 56) tad = 1 / 16 := by
    have h : ∀ i : Fin 4, dgt (label 56) (tad i) = 9 := by decide +kernel
    rw [labFac]
    change ∏ i : Fin 4, _ = _
    simp only [h, Fin.prod_univ_four]
    norm_num [Nat.factorial]
  have h2 : Tendsto (fun d : ℝ => 1 / 16 * ((1 / T) ^ (3 - d / 2) * Real.Gamma (3 - d / 2) ^ 4))
      toFour (𝓝 (1 / (16 * T))) := by
    have h3 : ContinuousAt (fun d : ℝ => 1 / 16 * ((1 / T) ^ (3 - d / 2) *
        Real.Gamma (3 - d / 2) ^ 4)) 4 := by
      have h4 : ContinuousAt (fun d : ℝ => 3 - d / 2) 4 := by fun_prop
      have h5 : ContinuousAt (fun d : ℝ => Real.Gamma (3 - d / 2)) 4 := by
        refine ContinuousAt.comp (g := Real.Gamma) ?_ h4
        refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      exact continuousAt_const.mul ((continuousAt_const.rpow h4
        (Or.inl (one_div_pos.2 hT).ne')).mul (h5.pow 4))
    have h6 := h3.tendsto.mono_left (nhdsWithin_le_nhds : toFour ≤ 𝓝 4)
    rw [show (3 : ℝ) - 4 / 2 = 1 by norm_num, Real.Gamma_one, Real.rpow_one] at h6
    refine h6.trans_eq ?_
    congr 1
    field_simp
  refine h2.congr' ?_
  filter_upwards [QED.FourLoop.SetThree.Num.toFour_dims] with d hd
  obtain ⟨h3, h4⟩ := tad_integral hT (hd.2.1.trans (by norm_num))
  have hI : Irr d := fun q h => hd.2.2 ⟨q, by exact_mod_cast h.symm⟩
  rw [lab, tad_isLabel.packVal_eq (Families.shell 0) (by decide +kernel) tad_base hT hI
    (by linarith [hd.1]) h3, Complex.ofReal_re, h4, h1]

/-- **The function number 56 is constant.** -/
theorem fn_tadpole {T : ℝ} (hT : 0 < T) : fn T 56 = 1 / 16 := by
  have h : pow 56 = 1 := by decide
  rw [fn, labVal, (tendsto_tadpole hT).limUnder_eq, h, pow_one]
  field_simp

end QED.FourLoop.LoopA

end
