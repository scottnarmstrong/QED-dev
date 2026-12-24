/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtLift
public import QED.ThreeLoopE.SetECtLowB
public import QED.ThreeLoopE.SetEF2bDens
import all QED.ThreeLoopE.SetEF3hNum
import QED.ChainProof.SetERegCont
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The self-energy factor of f2b in the counterterm density

`ctS₂` lifts the labels of f2b to the powers `(1, 1, 2, 1)`, the data `Y2b.data` to `(1, 1, 2, 2)`.
`ctTwoB_lift`: the two lifts have the same integral over the electrons, by a total derivative in the
last parameter. `intYB`: the unsubtracted term of `Y2b.data`, integrated over the electrons, is `-2`
times the factor of `ctS₂`, at all positive photon parameters and for every real `d ≥ 0`. The
electrons are massive, so no condition `d > 4` is needed.
-/

public section

open QED.Algebra.IBPCert QED.DimReg.LineCont QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum
open QED.ChainProof.SetEThree MvPolynomial MeasureTheory
open QED.ThreeLoopE.F2bBare (pad9 sgn)
open QED.ThreeLoopE.SetECert QED.ChainProof.SetECrossDom QED.DimReg.DilVal

namespace QED.ThreeLoopE.CtLowY

open CtLowB CtLift

/-! ### Integrability -/

/-- Bounded on the open quadrant. -/
private def Bd (g : (Fin 2 → ℝ) → ℂ) : Prop := ∃ K : ℝ, ∀ w ∈ orth (Fin 2), ‖g w‖ ≤ K

private theorem Bd.const (c : ℂ) : Bd fun _ => c := ⟨‖c‖, fun _ _ => le_rfl⟩

private theorem Bd.add {f g : (Fin 2 → ℝ) → ℂ} (hf : Bd f) (hg : Bd g) :
    Bd fun w => f w + g w := by
  obtain ⟨K, h⟩ := hf
  obtain ⟨K', h'⟩ := hg
  exact ⟨K + K', fun w hw => (norm_add_le _ _).trans (add_le_add (h w hw) (h' w hw))⟩

private theorem Bd.mul {f g : (Fin 2 → ℝ) → ℂ} (hf : Bd f) (hg : Bd g) :
    Bd fun w => f w * g w := by
  obtain ⟨K, h⟩ := hf
  obtain ⟨K', h'⟩ := hg
  refine ⟨K * K', fun w hw => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h w hw) (h' w hw) (norm_nonneg _) ((norm_nonneg _).trans (h w hw))

private theorem Bd.congr {f g : (Fin 2 → ℝ) → ℂ} (hf : Bd f) (h : ∀ w ∈ orth (Fin 2), g w = f w) :
    Bd g := by
  obtain ⟨K, hK⟩ := hf
  exact ⟨K, fun w hw => by rw [h w hw]; exact hK w hw⟩

private theorem Bd.real {f : (Fin 2 → ℝ) → ℝ} (K : ℝ) (h : ∀ w ∈ orth (Fin 2), 0 ≤ f w ∧ f w ≤ K) :
    Bd fun w => (f w : ℂ) :=
  ⟨K, fun w hw => by rw [Complex.norm_real, Real.norm_of_nonneg (h w hw).1]; exact (h w hw).2⟩

private theorem pos4 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {w : Fin 2 → ℝ} (hw : w ∈ orth (Fin 2)) :
    ∀ i, 0 < (![x, y, w 0, w 1] : Fin 4 → ℝ) i := by
  have hw := mem_orth.1 hw
  intro i; fin_cases i <;> [exact hx; exact hy; exact hw 0; exact hw 1]

private theorem append_eq (x y : ℝ) (w : Fin 2 → ℝ) :
    (Fin.append ![x, y, 1] w : Fin (3 + 2) → ℝ) = par ![x, y, w 0, w 1] := by
  funext i; fin_cases i <;> rfl

/-- Evaluation of the block variables. -/
local macro "blks" : tactic => `(tactic| (simp only [SetEF3h.hLit]
    <;> simp [F2bBare.blk, ChainProof.SetDModel.domVar, Fin.prod_univ_succ]))

private theorem bd_gPt (d : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v : Fin 10) :
    Bd fun w => gPt ctLine2b ctExt2b d (extT (Fin.append ![x, y, 1] w)) v := by
  have hU (w) (hw : w ∈ orth (Fin 2)) : 0 < U4 ![x, y, w 0, w 1] := U4_pos (pos4 hx hy hw)
  have hw' (w) (hw : w ∈ orth (Fin 2)) := mem_orth.1 hw
  have b0 : Bd fun w => zpt d ![x, y, w 0, w 1] 0 := by
    refine (Bd.real (f := fun w => 1 - x * ((y + w 1) / U4 ![x, y, w 0, w 1])) 1
      fun w hw => ?_).congr fun w _ => by simp [zpt]
    have h0 := hw' w hw 0; have h1 := hw' w hw 1; have h2 := hU w hw
    have h3 : x * ((y + w 1) / U4 ![x, y, w 0, w 1]) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one h2]
      simp only [U4, Matrix.cons_val]
      nlinarith [mul_pos h0 (add_pos hy h1), mul_pos hy h1]
    exact ⟨by linarith, sub_le_self _ (by positivity)⟩
  have b1 : Bd fun w => zpt d ![x, y, w 0, w 1] 1 := by
    refine (Bd.real (f := fun w => w 1 / (y + w 1)) 1 fun w hw => ?_).congr fun w _ => by simp [zpt]
    have h1 := hw' w hw 1
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have b2 : Bd fun w => zpt d ![x, y, w 0, w 1] 2 := by
    refine (Bd.real (f := fun w => (y + w 1) / U4 ![x, y, w 0, w 1] / 2) (1 / x)
      fun w hw => ?_).congr fun w _ => by simp [zpt]
    have h0 := hw' w hw 0; have h1 := hw' w hw 1; have h2 := hU w hw
    refine ⟨by positivity, (half_le_self (by positivity)).trans ?_⟩
    rw [div_le_div_iff₀ h2 hx]
    simp only [U4, Matrix.cons_val]
    nlinarith [mul_pos h0 (add_pos hy h1), mul_pos hy h1]
  have b3 : Bd fun w => zpt d ![x, y, w 0, w 1] 3 := by
    refine (Bd.real (f := fun w => (y + w 1)⁻¹ / 2) y⁻¹ fun w hw => ?_).congr fun w _ => by
      simp [zpt]
    have h1 := hw' w hw 1
    exact ⟨by positivity, (half_le_self (by positivity)).trans
      (inv_anti₀ hy (by linarith))⟩
  have b4 : Bd fun w => zpt d ![x, y, w 0, w 1] 4 := Bd.const (1 / 2)
  have hz : Bd fun _ => (0 : ℂ) := Bd.const 0
  have hn := Bd.const (-1)
  induction v using Fin.lastCases with
  | last => exact Bd.const d
  | cast v =>
    have h (w) (hw : w ∈ orth (Fin 2)) := gPt_par d (pos4 hx hy hw) v
    simp only [← append_eq] at h
    fin_cases v
    · exact b0.congr fun w hw => (h w hw).trans (by blks)
    · exact (b1.add (hn.mul (b0.mul b1))).congr fun w hw => (h w hw).trans (by blks)
    · exact hz.congr fun w hw => (h w hw).trans (by blks)
    · exact b2.congr fun w hw => (h w hw).trans (by blks)
    · exact (hn.mul (b1.mul b2)).congr fun w hw => (h w hw).trans (by blks)
    · exact hz.congr fun w hw => (h w hw).trans (by blks)
    · exact (b3.add ((b1.mul b1).mul b2)).congr fun w hw => (h w hw).trans (by
      blks; left; ring)
    · exact hz.congr fun w hw => (h w hw).trans (by blks)
    · exact b4.congr fun w hw => (h w hw).trans (by blks)

private theorem bd_aeval (d : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (P : MvPolynomial (Fin 10) ℤ) :
    Bd fun w => aeval (gPt ctLine2b ctExt2b d (extT (Fin.append ![x, y, 1] w))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using Bd.const (a : ℂ)
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P j hP => simpa only [map_mul, aeval_X] using hP.mul (bd_gPt d hx hy j)

private theorem measurable_term (k : Fin (3 + 2) → ℕ) (P : MvPolynomial (Fin 10) ℤ) (d : ℂ)
    (x y : ℝ) : Measurable fun w => term ctLine2b ctExt2b k P d (Fin.append ![x, y, 1] w) := by
  have hE (i) : Measurable fun w : Fin 2 → ℝ => extT (par ![x, y, w 0, w 1]) i := by
    fin_cases i <;> simp [extT, par] <;> fun_prop
  have hM (a b) : Measurable fun w : Fin 2 → ℝ =>
      gMat ctLine2b (extT (par ![x, y, w 0, w 1])) a b := by
    simp only [gMat, Matrix.of_apply]
    exact Finset.measurable_fun_sum _ fun i _ => (hE i).mul_const _
  have hV (a) : Measurable fun w : Fin 2 → ℝ =>
      gVec ctLine2b ctExt2b (extT (par ![x, y, w 0, w 1])) a := by
    simp only [gVec]
    exact Finset.measurable_fun_sum _ fun i _ => (hE i).mul_const _
  have hU : Measurable fun w : Fin 2 → ℝ => gU ctLine2b (extT (par ![x, y, w 0, w 1])) := by
    simp only [gU, Matrix.det_fin_three]; fun_prop
  have hA (a b) : Measurable fun w : Fin 2 → ℝ =>
      (gMat ctLine2b (extT (par ![x, y, w 0, w 1]))).adjugate a b := by
    simp only [Matrix.adjugate_fin_three]
    fin_cases a <;> fin_cases b <;> simp <;> fun_prop
  have hS (j) : Measurable fun w : Fin 2 → ℝ =>
      gS ctLine2b ctExt2b (extT (par ![x, y, w 0, w 1])) j := by
    simp only [gS, Matrix.mulVec, dotProduct]
    exact (Finset.measurable_fun_sum _ fun i _ => (hA j i).mul (hV i)).div hU
  have hF : Measurable fun w : Fin 2 → ℝ =>
      gF ctLine2b ctExt2b (extT (par ![x, y, w 0, w 1])) := by
    simp only [gF, Matrix.mulVec, dotProduct]
    exact Finset.measurable_fun_sum _ fun i _ => (hV i).mul
      (Finset.measurable_fun_sum _ fun j _ => (hA i j).mul (hV j))
  have hC (a b) : Measurable fun w : Fin 2 → ℝ => gC ctLine2b (extT (par ![x, y, w 0, w 1])) a b :=
    (hA a b).div (hU.const_mul 2)
  have hP (v) : Measurable fun w : Fin 2 → ℝ =>
      gPt ctLine2b ctExt2b d (extT (par ![x, y, w 0, w 1])) v := by
    fin_cases v
    exacts [(hS 0).complex_ofReal, (hS 1).complex_ofReal, (hS 2).complex_ofReal,
      (hC 0 0).complex_ofReal, (hC 0 1).complex_ofReal, (hC 0 2).complex_ofReal,
      (hC 1 1).complex_ofReal, (hC 1 2).complex_ofReal, (hC 2 2).complex_ofReal, measurable_const]
  have hQ : Measurable fun w : Fin 2 → ℝ =>
      aeval (gPt ctLine2b ctExt2b d (extT (par ![x, y, w 0, w 1]))) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simpa only [map_add] using hP.fun_add hQ
    | mul_X P j h => simpa only [map_mul, aeval_X] using h.fun_mul (hP j)
  have hm (i) : Measurable fun w : Fin 2 → ℝ => par ![x, y, w 0, w 1] i := by
    fin_cases i <;> simp [par] <;> fun_prop
  simp only [term, append_eq, gGauss]
  exact ((Finset.measurable_fun_prod _ fun i _ => ((hm i).complex_ofReal).pow_const _).mul
    ((hU.complex_ofReal.pow_const _).mul (hF.div hU).neg.exp.complex_ofReal)).mul hQ

/-- **The integrands of `ctTwoB` are integrable over the electrons** at fixed positive photon
parameters, for every dimension with nonnegative real part. -/
theorem integrable_term {d : ℂ} (hd : 0 ≤ d.re) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (k : Fin (3 + 2) → ℕ) (P : MvPolynomial (Fin 10) ℤ) :
    IntegrableOn (fun w => term ctLine2b ctExt2b k P d (Fin.append ![x, y, 1] w))
      (orth (Fin 2)) := by
  obtain ⟨K, hK⟩ := bd_aeval d hx hy P
  have hxy := mul_pos hx hy
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (fun _ => 1) (mem_orth.2 fun _ => one_pos))
  -- a power against the exponential
  have hp (n : ℕ) {t : ℝ} (ht : 0 < t) :
      t ^ n ≤ (18 / 5) ^ n * n.factorial * Real.exp (5 / 18 * t) := by
    have h1 := Real.pow_div_factorial_le_exp (5 / 18 * t) (by positivity) n
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    calc t ^ n = (18 / 5) ^ n * ((5 / 18) ^ n * t ^ n) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ (18 / 5) ^ n * (Real.exp (5 / 18 * t) * n.factorial) := by gcongr
      _ = _ := by ring
  let c (n : ℕ) : ℝ := (18 / 5) ^ n * n.factorial
  let K' : ℝ := x ^ k 0 * y ^ k 1 * (c (k 3) * c (k 4)) *
    ((x * y) ^ (-d.re / 2) * Real.exp (1 / 9 * (x + y + 1))) * K
  have hint : IntegrableOn (fun w : Fin 2 → ℝ => K' * ∏ j, Real.exp (-(5 / 18) * w j))
      (orth (Fin 2)) := by
    refine Integrable.const_mul ?_ _
    rw [orth, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun _ => exp_neg_integrableOn_Ioi 0 (by norm_num)
  refine Integrable.mono' hint (measurable_term k P d x y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with w hw
  have h0 := mem_orth.1 hw 0
  have h1 := mem_orth.1 hw 1
  have hβ : ∀ i, 0 ≤ extT (par ![x, y, w 0, w 1]) i := fun i => by
    fin_cases i <;> simp [extT, par] <;> positivity
  have hL : RcLines (3 + 2) ctLine2b ctExt2b := by decide
  have hU1 : x * y ≤ gU ctLine2b (extT (par ![x, y, w 0, w 1])) := by
    have h := rc_gU_ge hL hβ
    simpa [extT, par] using h
  have hU := hxy.trans_le hU1
  have hF := rc_exponent hL hβ (fun i hi => by
    simp only [extT, not_lt.2 hi, dite_false]) hU
  have hF' : 5 / 9 * (w 0 + w 1) - 1 / 9 * (x + y + 1) ≤
      gF ctLine2b ctExt2b (extT (par ![x, y, w 0, w 1])) /
        gU ctLine2b (extT (par ![x, y, w 0, w 1])) := by
    refine le_of_eq_of_le ?_ hF
    simp [Fin.sum_univ_succ, extT, par]; ring
  have hm : ‖∏ i, ((par ![x, y, w 0, w 1] i : ℝ) : ℂ) ^ k i‖ =
      x ^ k 0 * y ^ k 1 * (w 0 ^ k 3 * w 1 ^ k 4) := by
    simp [Fin.prod_univ_succ, par, abs_of_pos hx, abs_of_pos hy, abs_of_pos h0, abs_of_pos h1]
    ring_nf
  have hg : ‖gGauss ctLine2b ctExt2b d (extT (par ![x, y, w 0, w 1]))‖ ≤
      (x * y) ^ (-d.re / 2) * Real.exp (1 / 9 * (x + y + 1) - 5 / 9 * (w 0 + w 1)) := by
    rw [gGauss, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hU, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, show (-d / 2).re = -d.re / 2 by simp]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hxy hU1 (by linarith))
      (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
  have hK' : ‖aeval (gPt ctLine2b ctExt2b d (extT (Fin.append ![x, y, 1] w))) P‖ ≤ K := hK w hw
  rw [append_eq] at hK' ⊢
  rw [term, norm_mul, norm_mul, hm]
  calc _ ≤ x ^ k 0 * y ^ k 1 * ((c (k 3) * Real.exp (5 / 18 * w 0)) *
        (c (k 4) * Real.exp (5 / 18 * w 1))) *
        ((x * y) ^ (-d.re / 2) * Real.exp (1 / 9 * (x + y + 1) - 5 / 9 * (w 0 + w 1))) * K := by
        gcongr
        · exact hp _ h0
        · exact hp _ h1
    _ = K' * ∏ j, Real.exp (-(5 / 18) * w j) := by
        have e1 : Real.exp (1 / 9 * (x + y + 1) - 5 / 9 * (w 0 + w 1)) =
            Real.exp (1 / 9 * (x + y + 1)) * (Real.exp (-(5 / 18) * w 0) *
              Real.exp (-(5 / 18) * w 1)) * (Real.exp (-(5 / 18) * w 0) *
              Real.exp (-(5 / 18) * w 1)) := by
          simp only [← Real.exp_add]; congr 1; ring
        have e2 (t : ℝ) : Real.exp (5 / 18 * t) * Real.exp (-(5 / 18) * t) = 1 := by
          rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
        rw [e1, Fin.prod_univ_two]
        simp only [K']
        linear_combination (x ^ k 0 * y ^ k 1 * (c (k 3) * c (k 4)) * ((x * y) ^ (-d.re / 2) *
          Real.exp (1 / 9 * (x + y + 1))) * K * (Real.exp (-(5 / 18) * w 0) *
          Real.exp (-(5 / 18) * w 1))) * (Real.exp (5 / 18 * w 1) * Real.exp (-(5 / 18) * w 1) *
          e2 (w 0) + e2 (w 1))

/-! ### The lift -/

/-- **The lift of the last line of f2b from the power `1` to the power `2`** does not change a
factor `ctTwoB`. -/
theorem ctTwoB_lift (m : ℤ) {T : LinComb} (hT : ∀ t ∈ T, t.1.getD 3 0 ≤ 1) {d : ℂ} (hd : 0 ≤ d.re)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ctTwoB m 2 T d x y = ctTwoB m 1 T d x y := by
  have hf : ctFac [m, 2] = ctFac [m, 1] := by simp [ctFac]
  let k : Fin (3 + 2) → ℕ := fun i => (([1, 1, 0, m, 1] : List ℤ).getD i 0 - 1).toNat
  let k' : Fin (3 + 2) → ℕ := fun i => (([1, 1, 0, m, 2] : List ℤ).getD i 0 - 1).toNat
  have hk : k' = Function.update k (Fin.natAdd 3 1) 1 := by
    funext i; fin_cases i <;> rfl
  have hN : ctNum ctLine2b ctExt2b [1, 1, 0, m, 2] (ctPad2 T) =
      gOp ctLine2b ctExt2b 4 (ctNum ctLine2b ctExt2b [1, 1, 0, m, 1] (ctPad2 T)) := by
    refine ctNum_succ 4 fun t ht => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have h := hT u hu
    funext i
    fin_cases i <;> simp [gPow, Function.update]
    simp only [List.getD_eq_getElem?_getD] at h
    omega
  have h := eInt_lift (L := ctLine2b) (e := ctExt2b) (q := 2) (by decide) (k := k) (k' := k')
    (j := 1) rfl hk (P := ctNum ctLine2b ctExt2b [1, 1, 0, m, 1] (ctPad2 T)) (d := d)
    (a := ![x, y, 1]) (fun w hw => by
      rw [append_eq, gU_par]; exact U4_pos (pos4 hx hy hw))
    (integrable_term hd hx hy _ _) (integrable_term hd hx hy _ _)
  rw [ctTwoB, ctTwoB, hf]
  refine congrArg _ (Eq.trans ?_ h)
  rw [show (Fin.natAdd 3 (1 : Fin 2)).castLE (by decide) = (4 : Fin 9) from rfl, ← hN]
  rfl

/-! ### The data -/

theorem chkY : nChk ctLine2b ctExt2b sgT [1, 1, 0, 2, 2, 0, 0, 0, 0]
    (ctPad2 (f2bS0Target ++ F2bBare.s0Completion)) F2bBare.blk F2bBare.atm (-2)
    (ThmR.Y2b.data.terms.getD 0 ⟨0, [], []⟩).num = true := by decide +kernel

private theorem gMat_b (α : Fin 4 → ℝ) : gMat ctLine2b (extT (par α)) =
    gMat F2bBare.line (F2bBare.pad4 α) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gMat, ctLine2b, F2bBare.line, extT, par, F2bBare.pad4, Fin.sum_univ_succ]

private theorem gVec_b (α : Fin 4 → ℝ) : gVec ctLine2b ctExt2b (extT (par α)) =
    gVec F2bBare.line F2bBare.lineExt (F2bBare.pad4 α) := by
  ext i
  fin_cases i <;> simp [gVec, ctLine2b, ctExt2b, F2bBare.line, F2bBare.lineExt, extT, par,
    F2bBare.pad4, Fin.sum_univ_succ]

/-- **The unsubtracted term of `Y2b.data`**, pointwise, at the powers `(1, 1, 2, 2)`. -/
theorem ctYB {α : Fin 4 → ℝ} (h : ∀ i, 0 < α i) (d : ℝ) : Y2bFix.trm 0 d α =
    -2 * ctInt ctLine2b ctExt2b [1, 1, 0, 2, 2] (ctPad2 (f2bS0Target ++ F2bBare.s0Completion)) d
      (par α) := by
  have h2 (t : List ℤ × Poly) (ht : t ∈ f2bS0Target ++ F2bBare.s0Completion) :
      Poly.eval (d : ℂ) t.2 * (sgn t.1 : ℂ) *
        f2bSplit5.dens (toVec 5 t.1) ![1, 1, 2, 2] d α =
      ((∏ i, (α i : ℂ) ^ ((![1, 1, 2, 2] : Fin 4 → ℤ) i - 1) *
        (Complex.Gamma ((![1, 1, 2, 2] : Fin 4 → ℤ) i))⁻¹) *
        gGauss F2bBare.line F2bBare.lineExt d (F2bBare.pad4 α)) *
        aeval (gPt F2bBare.line F2bBare.lineExt d (F2bBare.pad4 α))
          (C (sgn (t.1 ++ [0, 0, 0, 0])) * gDim t.2 * gOpPow F2bBare.line F2bBare.lineExt
            (gPow (F2bBare.pw ![1, 1, 2, 2]) (t.1 ++ [0, 0, 0, 0]))) := by
    have h3 : sgn (t.1 ++ [0, 0, 0, 0]) = sgn t.1 := by simp [sgn]
    have h9 : gPt F2bBare.line F2bBare.lineExt d (F2bBare.pad4 α) 9 = d := rfl
    have h5 : ∀ t ∈ f2bS0Target ++ F2bBare.s0Completion, t.1.length = 5 := by decide +kernel
    rw [F2bBare.dens_eq h d _ (h5 t ht), h3, map_mul, map_mul, aeval_gDim, h9, aeval_C,
      algebraMap_int_eq, eq_intCast]
    ring
  rw [F2bBare.trm0 h d, List.map_congr_left h2, List.sum_map_mul_left,
    CtLow.ctInt_eq (gMat_b α) (gVec_b α) (by decide) chkY (by decide) F2bBare.chk0 (d := d)
      (z := F2bBare.zpt d α) rfl (F2bBare.gPt_pad4 d h), map_list_sum, pad9, List.map_map,
    List.map_map]
  simp [Fin.prod_univ_succ, F2bBare.pw, par, mul_assoc, Function.comp_def]

/-- **The unsubtracted term of `Y2b.data` integrated over the electrons** is `-2` times the factor
of f2b in `ctS₂`. -/
theorem intYB {d : ℝ} (hd : 0 ≤ d) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ w in orth (Fin 2), Y2bFix.trm 0 d ![x, y, w 0, w 1] =
      -2 * ctTwoB 2 1 (f2bS0Target ++ F2bBare.s0Completion) d x y := by
  have h1 : ctFac [2, 2] = 1 := by simp [ctFac]
  rw [← ctTwoB_lift 2 (by decide +kernel) (by simpa using hd) hx hy, ctTwoB, h1, one_mul, eInt,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_orth fun w hw => ?_
  simp only [append_eq]
  exact ctYB (pos4 hx hy hw) d

end QED.ThreeLoopE.CtLowY
