/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.LabelLink
public import QED.FourLoop.SetOneD.Num.TableNone
public import QED.FourLoop.SetOneD.Num.WordWick
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Values of the labels with one loop momentum

* `two_integral`: the integral over the parameters of two lines, for all powers with a positive
  total exponent.
* `bubble_val`, `tadpole_val`: the values of the labels with two lines and with one line, when
  their integrals converge.
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.DimReg
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.OneLoop

noncomputable section

/-- The density of two lines with the powers `a + 1` and `b + 1`, without the factorials. -/
def twoDens (a b : ℕ) (d s : ℝ) (β : Fin 2 → ℝ) : ℝ :=
  β 0 ^ a * β 1 ^ b * ((β 0 + β 1) ^ (-d / 2) *
    Real.exp (-(β 0 + β 1) - s * (β 0 * β 1 / (β 0 + β 1))))

/-- The integrand over the fraction `x` of the first line. -/
def lineValue (a b : ℕ) (d s x : ℝ) : ℝ :=
  x ^ a * (1 - x) ^ b * (1 + turnRate s x) ^ (d / 2 - (a + b + 2))

theorem gamma_int {q b : ℝ} (hq : 0 < q) (hb : 0 < b) :
    HasInt (fun T : ℝ => T ^ (q - 1) * Real.exp (-(b * T))) (Real.Gamma q * b ^ (-q)) := by
  constructor
  · refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q - 1) (b := b)
      (by linarith) one_pos hb).congr_fun (fun T _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  · rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hq hb, one_div, Real.inv_rpow hb.le,
      Real.rpow_neg hb.le, mul_comm]

/-- The density in the total parameter `T` and the fraction `x`. -/
theorem twoDens_turn (a b : ℕ) (d s : ℝ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    T * twoDens a b d s ![T * x, T * (1 - x)] = x ^ a * (1 - x) ^ b *
      (T ^ ((a + b + 2 - d / 2) - 1 : ℝ) * Real.exp (-((1 + turnRate s x) * T))) := by
  have e1 : T * x + T * (1 - x) = T := by ring
  have e2 : T ^ ((a + b + 2 - d / 2) - 1 : ℝ) = T * (T ^ a * T ^ b) * T ^ (-d / 2) := by
    rw [show ((a + b + 2 - d / 2) - 1 : ℝ) = -d / 2 + ((1 + (a + b) : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_add hT, Real.rpow_natCast, pow_add, pow_add, pow_one]
    ring
  have e3 : -T - s * (T * x * (T * (1 - x)) / T) = -((1 + turnRate s x) * T) := by
    rw [turnRate]
    field_simp
    ring
  simp only [twoDens, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2, e3, mul_pow]
  ring

variable {a b : ℕ} {d s : ℝ}

theorem base_pos (hs : 0 ≤ s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < 1 + turnRate s x := by
  linarith [turnRate_nonneg hs hx]

/-- **The integral over two lines.** -/
theorem two_integral (hd : d / 2 < a + b + 2) (hs : 0 ≤ s) :
    IntegrableOn (twoDens a b d s) (posT 2) ∧ ∫ β in posT 2, twoDens a b d s β =
      Real.Gamma (a + b + 2 - d / 2) * ∫ x in (0 : ℝ)..1, lineValue a b d s x := by
  set q : ℝ := a + b + 2 - d / 2 with eq
  have hq : 0 < q := by linarith
  set F : ℝ × ℝ → ℝ := fun p => p.2 ^ a * (1 - p.2) ^ b *
    (p.1 ^ (q - 1) * Real.exp (-((1 + turnRate s p.2) * p.1))) with eF
  have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hi : Integrable F
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hG : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) := by simp
    refine (Integrable.mul_prod (gamma_int hq one_pos).1 hG).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      simp only [eF, turnRate]
      fun_prop
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem hS] with p hp
      obtain ⟨T, x⟩ := p
      have hT : 0 < T := hp.1
      have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hp.2.1.le, hp.2.2.le⟩
      have h1 : 0 ≤ 1 - x := sub_nonneg.2 hx.2
      have h2 : x ^ a * (1 - x) ^ b ≤ 1 :=
        (mul_le_of_le_one_left (pow_nonneg h1 b) (pow_le_one₀ hx.1 hx.2)).trans
          (pow_le_one₀ h1 (by linarith [hx.1]))
      have h3 : 0 ≤ x ^ a * (1 - x) ^ b := mul_nonneg (pow_nonneg hx.1 a) (pow_nonneg h1 b)
      have h4 : 0 < T ^ (q - 1) := Real.rpow_pos_of_pos hT _
      have h5 : Real.exp (-((1 + turnRate s x) * T)) ≤ Real.exp (-(1 * T)) :=
        Real.exp_le_exp.2 (by nlinarith [turnRate_nonneg hs hx])
      simp only [eF, Real.norm_eq_abs, mul_one]
      rw [abs_of_nonneg (mul_nonneg h3 (mul_nonneg h4.le (Real.exp_pos _).le))]
      exact (mul_le_of_le_one_left (mul_nonneg h4.le (Real.exp_pos _).le) h2).trans
        (mul_le_mul_of_nonneg_left h5 h4.le)
  have he : ∫ p, F p ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1)) =
      Real.Gamma q * ∫ x in (0 : ℝ)..1, lineValue a b d s x := by
    rw [integral_prod_symm _ hi, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [eF]
    rw [integral_const_mul, (gamma_int hq (base_pos hs ⟨hx.1.le, hx.2.le⟩)).2, lineValue,
      show -q = d / 2 - (a + b + 2) by rw [eq]; ring]
    ring
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hf : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      HasFDerivWithinAt turnMap (turnDeriv p) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) p :=
    fun p _ => (turnMap_deriv p).hasFDerivWithinAt
  set g : ℝ × ℝ → ℝ := fun p => twoDens a b d s ![p.1, p.2] with hg
  have hpt : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      |(turnDeriv p).det| • g (turnMap p) = F p := fun p hp => by
    have hT : 0 < p.1 := hp.1
    rw [turnDeriv_det, abs_neg, abs_of_pos hT, smul_eq_mul]
    exact twoDens_turn a b d s hT p.2
  rw [Measure.prod_restrict] at hi he
  have i1 : IntegrableOn g (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    rw [← turnMap_image, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hf
      turnMap_inj]
    exact IntegrableOn.congr_fun hi (fun p hp => (hpt p hp).symm) hS
  have i2 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g p =
      Real.Gamma q * ∫ x in (0 : ℝ)..1, lineValue a b d s x := by
    rw [← turnMap_image, integral_image_eq_integral_abs_det_fderiv_smul volume hS hf turnMap_inj,
      setIntegral_congr_fun hS hpt]
    exact he
  have mp := volume_preserving_finTwoArrow ℝ
  have e1 : posT 2 = MeasurableEquiv.finTwoArrow ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    ext β
    exact Fin.forall_fin_two
  have e2 : twoDens a b d s = g ∘ MeasurableEquiv.finTwoArrow := by
    funext β
    simp only [hg, Function.comp]
    congr 1
    funext i
    fin_cases i <;> rfl
  constructor
  · rw [e1, e2]
    exact (mp.integrableOn_comp_preimage MeasurableEquiv.finTwoArrow.measurableEmbedding).2 i1
  · rw [← i2, e1]
    conv_lhs => rw [e2]
    exact mp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding g _

/-! ### The labels -/

/-- The two lines of the loop. The first line carries the external momentum. -/
def bubble : Sector := ⟨1, [(1, [1, -1]), (1, [1, 0])], []⟩

/-- One line. -/
def tadpole : Sector := ⟨1, [(1, [1, 0])], []⟩

theorem orth_two (n : ℕ) : DilVal.orth (Fin n) = posT n := by
  ext x
  simp [DilVal.mem_orth, posT]

/-- With one loop momentum the determinant and the coefficient of the external square are those of
a matrix with two rows. -/
theorem one_loop (Q : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) : (loopBlock Q).det = Q 0 0 ∧
    schur Q = Q 1 1 - Q 0 1 * ((Q 0 0)⁻¹ * Q 0 1) := by
  have h : (loopBlock Q).det = Q 0 0 := by
    rw [Matrix.det_fin_one]
    rfl
  refine ⟨h, ?_⟩
  have h2 : (loopBlock Q)⁻¹ 0 0 = (Q 0 0)⁻¹ := by
    rw [Matrix.inv_def, h, Matrix.adjugate_fin_one]
    simp
  rw [schur, dotProduct, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one, h2]
  rfl

theorem bubble_gauss (d s : ℝ) (y : ℕ → ℝ) (hy : y 0 + y 1 ≠ 0) :
    Label.gauss bubble d s y = (y 0 + y 1) ^ (-d / 2) *
      Real.exp (-(y 0 + y 1) - s * (y 0 * y 1 / (y 0 + y 1))) := by
  obtain ⟨h1, h2⟩ := one_loop (Label.form bubble y)
  have e00 : Label.form bubble y (0 : Fin 2) (0 : Fin 2) = y 0 + y 1 := by
    simp [Label.form, bubble, Finset.sum_range_succ]
  have e01 : Label.form bubble y (0 : Fin 2) (1 : Fin 2) = -y 0 := by
    simp [Label.form, bubble, Finset.sum_range_succ]
  have e11 : Label.form bubble y (1 : Fin 2) (1 : Fin 2) = y 0 := by
    simp [Label.form, bubble, Finset.sum_range_succ]
  rw [e00] at h1 h2
  rw [e01, e11] at h2
  have h3 : ∑ k ∈ Finset.range bubble.lines.length,
      ((bubble.lines.getD k (0, [])).1 : ℝ) * y k = y 0 + y 1 := by
    simp [bubble, Finset.sum_range_succ]
  have h4 : y 0 - -y 0 * ((y 0 + y 1)⁻¹ * -y 0) = y 0 * y 1 / (y 0 + y 1) := by
    field_simp
    ring
  rw [Label.gauss_schur, h3]
  exact congrArg₂ (fun u v => u ^ (-d / 2) * Real.exp (-(y 0 + y 1) - s * v)) h1 (h2.trans h4)

theorem bubble_dens (a b : ℕ) (d s : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ posT 2) :
    Label.dens ⟨bubble, [a + 1, b + 1], []⟩ d s x =
      ((a.factorial : ℝ) * b.factorial)⁻¹ * twoDens a b d s x := by
  have hU : x 0 + x 1 ≠ 0 := (add_pos (hx 0) (hx 1)).ne'
  change (∏ i : Fin 2, x i ^ ([a + 1, b + 1].getD i 0 - 1) /
    ([a + 1, b + 1].getD i 0 - 1).factorial) *
      Label.gauss bubble d s (fun k => if h : k < 2 then x ⟨k, h⟩ else 0) = _
  rw [Fin.prod_univ_two, bubble_gauss d s _ hU, twoDens]
  change x 0 ^ a / (a.factorial : ℝ) * (x 1 ^ b / (b.factorial : ℝ)) *
    ((x 0 + x 1) ^ (-d / 2) * Real.exp (-(x 0 + x 1) - s * (x 0 * x 1 / (x 0 + x 1)))) = _
  field_simp

/-- **The value of a label with two lines**, when its integral converges. -/
theorem bubble_val (hd : d / 2 < a + b + 2) (hs : 0 ≤ s) :
    Label.val ⟨bubble, [a + 1, b + 1], []⟩ d s = ((a.factorial : ℝ) * b.factorial)⁻¹ *
      (Real.Gamma (a + b + 2 - d / 2) * ∫ x in (0 : ℝ)..1, lineValue a b d s x) := by
  obtain ⟨h1, h2⟩ := two_integral (a := a) (b := b) hd hs
  refine Label.val_eq ?_
  have h3 := (h1.const_mul ((a.factorial : ℝ) * b.factorial)⁻¹).ofReal (𝕜 := ℂ)
  rw [← orth_two] at h3
  have h4 := DilVal.HasVal.of_integrableOn h3
  rw [← h2, ← integral_const_mul, ← orth_two, ← integral_complex_ofReal]
  exact h4.congr fun x hx => congrArg _ (bubble_dens a b d s (orth_two 2 ▸ hx)).symm

theorem tadpole_gauss (d s : ℝ) (y : ℕ → ℝ) :
    Label.gauss tadpole d s y = y 0 ^ (-d / 2) * Real.exp (-y 0) := by
  obtain ⟨h1, h2⟩ := one_loop (Label.form tadpole y)
  have e00 : Label.form tadpole y (0 : Fin 2) (0 : Fin 2) = y 0 := by
    simp [Label.form, tadpole]
  have e01 : Label.form tadpole y (0 : Fin 2) (1 : Fin 2) = 0 := by
    simp [Label.form, tadpole]
  have e11 : Label.form tadpole y (1 : Fin 2) (1 : Fin 2) = 0 := by
    simp [Label.form, tadpole]
  rw [e00] at h1 h2
  rw [e01, e11, zero_mul, sub_zero] at h2
  have h3 : ∑ k ∈ Finset.range tadpole.lines.length,
      ((tadpole.lines.getD k (0, [])).1 : ℝ) * y k = y 0 := by
    simp [tadpole]
  rw [Label.gauss_schur, h3]
  refine (congrArg₂ (fun u v => u ^ (-d / 2) * Real.exp (-y 0 - s * v)) h1 h2).trans ?_
  simp

/-- **The value of a label with one line**, when its integral converges. -/
theorem tadpole_val {n : ℕ} (hd : d / 2 < n + 1) :
    Label.val ⟨tadpole, [n + 1], []⟩ d s =
      (n.factorial : ℝ)⁻¹ * Real.Gamma (n + 1 - d / 2) := by
  have hG := (gamma_int (q := n + 1 - d / 2) (b := 1) (by linarith) one_pos).smul
    (n.factorial : ℝ)⁻¹
  rw [Real.one_rpow, mul_one] at hG
  set f : ℝ → ℝ := fun T => (n.factorial : ℝ)⁻¹ *
    (T ^ ((n + 1 - d / 2) - 1 : ℝ) * Real.exp (-(1 * T))) with hf
  have mp := volume_preserving_funUnique (Fin 1) ℝ
  have e1 : DilVal.orth (Fin 1) = MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioi (0 : ℝ) := by
    ext x
    simp [DilVal.mem_orth]
  have h1 : IntegrableOn (fun x : Fin 1 → ℝ => f (x 0)) (DilVal.orth (Fin 1)) := by
    rw [e1]
    exact (mp.integrableOn_comp_preimage
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).2 hG.1
  have h2 : ∫ x in DilVal.orth (Fin 1), f (x 0) =
      (n.factorial : ℝ)⁻¹ * Real.Gamma (n + 1 - d / 2) := by
    rw [e1, ← hG.2]
    exact mp.setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding f _
  refine Label.val_eq ?_
  have h4 := DilVal.HasVal.of_integrableOn (h1.ofReal (𝕜 := ℂ))
  rw [← h2, ← integral_complex_ofReal]
  refine h4.congr fun x hx => congrArg _ ?_
  have hT : 0 < x 0 := DilVal.mem_orth.1 hx 0
  change _ = (∏ i : Fin 1, x i ^ ([n + 1].getD i 0 - 1) / ([n + 1].getD i 0 - 1).factorial) *
    Label.gauss tadpole d s (fun k => if h : k < 1 then x ⟨k, h⟩ else 0)
  rw [Fin.prod_univ_one, tadpole_gauss]
  change _ = x 0 ^ n / (n.factorial : ℝ) * (x 0 ^ (-d / 2) * Real.exp (-x 0))
  have e2 : x 0 ^ ((n + 1 - d / 2) - 1 : ℝ) = x 0 ^ n * x 0 ^ (-d / 2) := by
    rw [show ((n + 1 - d / 2) - 1 : ℝ) = (n : ℝ) + -d / 2 by ring, Real.rpow_add hT,
      Real.rpow_natCast]
  simp only [hf, e2, one_mul]
  ring

end

end QED.FourLoop.QuenchedLoop.Num.OneLoop
end
