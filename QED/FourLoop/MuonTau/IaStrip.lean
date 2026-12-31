module

public import QED.FourLoop.MuonTau.StripPolarization
public import QED.Quadrature.StripBudget
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The strip quadrature error for the three-bubble integrals -/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped Real
open QED.Quadrature.Strip QED.TotalProof.LeptonInt

namespace QED.FourLoop.MuonTau

noncomputable section

/-- The photon weight multiplied by the derivative of the logistic map. -/
def logisticWeight (z : ℂ) : ℂ := exp z / (1 + exp z) ^ 3

private theorem weight_den_bound {z : ℂ} (hz : |z.im| ≤ 6 / 5) :
    (1 + Real.exp z.re) / 4 ≤ ‖1 + exp z‖ := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := z.im)
  have hsq : z.im ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
    rw [← sq_abs z.im]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hcos : 1 / 4 ≤ Real.cos z.im := by linarith
  calc _ ≤ (1 + exp z).re := by
        rw [add_re, one_re, exp_re]
        linarith [mul_le_mul_of_nonneg_left hcos (Real.exp_pos z.re).le]
    _ ≤ _ := re_le_norm _

private theorem weight_differentiable {z : ℂ} (hz : |z.im| ≤ 6 / 5) :
    DifferentiableAt ℂ logisticWeight z := by
  have h : (1 + exp z) ≠ 0 := by
    intro h0
    have hb := weight_den_bound hz
    rw [h0, norm_zero] at hb
    linarith [Real.exp_pos z.re]
  unfold logisticWeight
  exact differentiable_exp.differentiableAt.div (by fun_prop) (pow_ne_zero _ h)

private theorem weight_bound {z : ℂ} (hz : |z.im| ≤ 6 / 5) :
    ‖logisticWeight z‖ ≤ 64 * (Real.exp z.re / (1 + Real.exp z.re) ^ 3) := by
  have hp : 0 < (1 + Real.exp z.re) / 4 := by positivity
  unfold logisticWeight
  rw [norm_div, norm_pow, norm_exp]
  calc _ ≤ Real.exp z.re / ((1 + Real.exp z.re) / 4) ^ 3 := by
        gcongr
        exact weight_den_bound hz
    _ = _ := by field_simp; ring

/-- The product of three fixed insertions with the photon weight. -/
def stripTriple (a b c : ℝ) (z : ℂ) : ℂ := logisticWeight z *
  stripInsertion spectralWeightTwo a z * stripInsertion spectralWeightTwo b z *
    stripInsertion spectralWeightTwo c z

private theorem triple_differentiable (a b c : ℝ) {z : ℂ} (hz : |z.im| < 6 / 5) :
    DifferentiableAt ℂ (stripTriple a b c) z := by
  unfold stripTriple
  exact (((weight_differentiable hz.le).mul
    (stripInsertion_differentiable spectralWeightTwo_integrable a hz)).mul
    (stripInsertion_differentiable spectralWeightTwo_integrable b hz)).mul
    (stripInsertion_differentiable spectralWeightTwo_integrable c hz)

private theorem bubble_left {y p : ℝ} (hy : y ∈ Icc 0 1) (_hp : p ≤ 0) :
    bubble y (logistic p) ≤ Real.exp (2 * p) := by
  have hx := logistic_mem p
  have hw : 0 < 1 - logistic p := by linarith [hx.2]
  have h := bubble_le hy.1 hy.2 hx
  have hU : logistic p ^ 2 / (1 - logistic p) = Real.exp (2 * p) / (1 + Real.exp p) := by
    rw [logistic_one_sub, show Real.exp (2 * p) = Real.exp p ^ 2 by simpa using Real.exp_nat_mul p 2]
    unfold logistic
    field_simp
  have h' := piHatTwo_le_div (show 0 ≤ logistic p ^ 2 / (1 - logistic p) by positivity)
  have h'' : logistic p ^ 2 / (1 - logistic p) ≤ Real.exp (2 * p) := by
    rw [hU]
    exact div_le_self (by positivity) (by linarith [Real.exp_pos p])
  simp only [bubble, one_pow, one_mul] at h ⊢
  linarith [Real.exp_pos (2 * p)]

private theorem bubble_right {y p : ℝ} (hy : y ∈ Icc 0 1) (hp : 0 ≤ p) :
    bubble y (logistic p) ≤ Real.exp (p / 3) := by
  have hx := logistic_mem p
  have h := bubble_le hy.1 hy.2 hx
  simp only [bubble, one_pow, one_mul] at h ⊢
  have hl := piHatTwo_photon_le_log hx
  have heq : -Real.log (1 - logistic p) = Real.log (1 + Real.exp p) := by
    rw [logistic_one_sub, one_div, Real.log_inv, neg_neg]
  rw [heq] at hl
  have hlog : Real.log (1 + Real.exp p) ≤ 1 + p := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have he : 1 ≤ Real.exp p := by simpa using Real.exp_le_exp.mpr hp
    nlinarith [Real.exp_one_gt_d9, mul_nonneg (sub_nonneg.2 he) (show 0 ≤ Real.exp 1 - 2 by linarith [Real.exp_one_gt_d9])]
  have hlin := Real.add_one_le_exp (p / 3)
  linarith

private theorem triple_bound_real {a b c : ℝ} {z : ℂ} (hz : |z.im| ≤ 6 / 5) {B : ℝ} (hB : 0 ≤ B)
    (h1 : bubble a (logistic z.re) ≤ B) (h2 : bubble b (logistic z.re) ≤ B)
    (h3 : bubble c (logistic z.re) ≤ B) :
    ‖stripTriple a b c z‖ ≤ 4096 * (Real.exp z.re / (1 + Real.exp z.re) ^ 3) * B ^ 3 := by
  have hx := logistic_mem z.re
  have h1' := (norm_stripTwo_le a hz).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have h2' := (norm_stripTwo_le b hz).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have h3' := (norm_stripTwo_le c hz).trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  unfold stripTriple
  simp only [norm_mul]
  calc
    _ ≤ (64 * (Real.exp z.re / (1 + Real.exp z.re) ^ 3)) * (4 * B) * (4 * B) * (4 * B) := by
      gcongr
      exact weight_bound hz
    _ = _ := by ring

private theorem triple_left {a b c : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hc : c ∈ Icc 0 1) {z : ℂ} (hz : |z.im| ≤ 6 / 5) (hp : z.re ≤ 0) :
    ‖stripTriple a b c z‖ ≤ 4096 * Real.exp (7 * z.re) := by
  refine (triple_bound_real hz (by positivity)
    (bubble_left ha hp) (bubble_left hb hp) (bubble_left hc hp)).trans ?_
  have h1 : Real.exp z.re / (1 + Real.exp z.re) ^ 3 ≤ Real.exp z.re :=
    div_le_self (by positivity) (one_le_pow₀ (by linarith [Real.exp_pos z.re]))
  calc 4096 * (Real.exp z.re / (1 + Real.exp z.re) ^ 3) * Real.exp (2 * z.re) ^ 3
      ≤ 4096 * Real.exp z.re * Real.exp (2 * z.re) ^ 3 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem triple_right {a b c : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hc : c ∈ Icc 0 1) {z : ℂ} (hz : |z.im| ≤ 6 / 5) (hp : 0 ≤ z.re) :
    ‖stripTriple a b c z‖ ≤ 4096 * Real.exp (-z.re) := by
  refine (triple_bound_real hz (by positivity)
    (bubble_right ha hp) (bubble_right hb hp) (bubble_right hc hp)).trans ?_
  have h1 : Real.exp z.re / (1 + Real.exp z.re) ^ 3 ≤ Real.exp (-2 * z.re) := by
    calc _ ≤ Real.exp z.re / Real.exp z.re ^ 3 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; ring
  calc 4096 * (Real.exp z.re / (1 + Real.exp z.re) ^ 3) * Real.exp (z.re / 3) ^ 3
      ≤ 4096 * Real.exp (-2 * z.re) * Real.exp (z.re / 3) ^ 3 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- A decaying majorant of the cubic strip integrand. -/
def tripleMajorant (p : ℝ) : ℝ := 4096 * Real.exp (-|p|)

private theorem triple_majorizes {a b c : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hc : c ∈ Icc 0 1) {z : ℂ} (hz : |z.im| ≤ 6 / 5) :
    ‖stripTriple a b c z‖ ≤ tripleMajorant z.re := by
  rcases le_total z.re 0 with hp | hp
  · refine (triple_left ha hb hc hz hp).trans ?_
    rw [tripleMajorant, abs_of_nonpos hp, neg_neg]
    gcongr
    linarith
  · rw [tripleMajorant, abs_of_nonneg hp]
    exact triple_right ha hb hc hz hp

private theorem majorant_left : IntegrableOn tripleMajorant (Iic 0) := by
  refine ((integrableOn_exp_Iic 0).const_mul 4096).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with p hp
  rw [tripleMajorant, abs_of_nonpos hp, neg_neg]

private theorem majorant_right : IntegrableOn tripleMajorant (Ioi 0) := by
  refine ((integrableOn_exp_neg_Ioi 0).const_mul 4096).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  rw [tripleMajorant, abs_of_nonneg hp.le]

private theorem majorant_integrable : Integrable tripleMajorant := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨majorant_left, majorant_right⟩

private theorem majorant_integral : ∫ p : ℝ, tripleMajorant p = 8192 := by
  rw [← integral_add_compl measurableSet_Iic majorant_integrable, compl_Iic]
  have h1 : ∫ p in Iic (0 : ℝ), tripleMajorant p = 4096 := by
    rw [show (∫ p in Iic (0 : ℝ), tripleMajorant p) = ∫ p in Iic (0 : ℝ), 4096 * Real.exp p by
      exact setIntegral_congr_fun measurableSet_Iic fun p hp => by rw [tripleMajorant, abs_of_nonpos hp, neg_neg],
      integral_const_mul, integral_exp_Iic_zero, mul_one]
  have h2 : ∫ p in Ioi (0 : ℝ), tripleMajorant p = 4096 := by
    rw [show (∫ p in Ioi (0 : ℝ), tripleMajorant p) = ∫ p in Ioi (0 : ℝ), 4096 * Real.exp (-p) by
      exact setIntegral_congr_fun measurableSet_Ioi fun p hp => by rw [tripleMajorant, abs_of_nonneg hp.le],
      integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [h1,h2]
  norm_num

private theorem majorant_decay : ∃ b : ℝ, 1 < b ∧ tripleMajorant =O[cocompact ℝ] fun x => |x| ^ (-b) := by
  refine ⟨2, by norm_num, Asymptotics.IsBigO.of_bound 8192 ?_⟩
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop 1] with p hp
  rw [Real.norm_eq_abs] at hp
  have hpos : 0 < |p| := lt_of_lt_of_le zero_lt_one hp
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg p)
  rw [tripleMajorant, Real.norm_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg p),
    Real.norm_of_nonneg (by positivity), Real.exp_neg]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [Real.rpow_two]
  have h' : |p| ^ 2 ≤ 2 * Real.exp |p| := by linarith [abs_nonneg p]
  calc 4096 * |p| ^ 2 ≤ 4096 * (2 * Real.exp |p|) := mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = _ := by ring

/-- The exact spectral cubic integrand satisfies the strip theorem with half-width one. -/
theorem triple_stripBound {a b c : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) :
    StripBound (stripTriple a b c) 1 tripleMajorant where
  nonneg := by norm_num
  cont := fun z hz => (triple_differentiable a b c (by change |z.im| ≤ 1 at hz; linarith)).continuousAt.continuousWithinAt
  diff := fun z hz => (triple_differentiable a b c (by change |z.im| < 1 at hz; linarith)).differentiableWithinAt
  bound := fun z hz => triple_majorizes ha hb hc (by linarith)
  integrable := majorant_integrable
  decay := majorant_decay

/-- The exact real cubic integrand is the restriction of the strip lift after the logistic map. -/
theorem stripTriple_real (a b c p : ℝ) : stripTriple a b c (p : ℂ) = Complex.ofReal
    (logistic p * (1 - logistic p) * ((1 - logistic p) *
      bubble a (logistic p) * bubble b (logistic p) * bubble c (logistic p))) := by
  unfold stripTriple logisticWeight
  rw [stripInsertion_two_real, stripInsertion_two_real, stripInsertion_two_real, logistic_one_sub]
  unfold logistic
  rw [← ofReal_exp]
  push_cast
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- The finite trapezoid grid gives a small absolute error for any three ratios in `[0,1]`. -/
theorem triple_rule_error {a b c : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hc : c ∈ Icc 0 1) :
    ‖finiteRule (stripTriple a b c) (1 / 11) 638 748 -
      Complex.ofReal (∫ x in (0 : ℝ)..1, (1 - x) * bubble a x * bubble b x * bubble c x)‖ ≤ 1e-24 := by
  have hr : (∫ p : ℝ, stripTriple a b c (p : ℂ)) =
      Complex.ofReal (∫ x in (0 : ℝ)..1, (1 - x) * bubble a x * bubble b x * bubble c x) := by
    rw [integral_logistic, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ (stripTriple_real a b c))
  let g : ℝ → ℝ := fun x => 4096 * Real.exp (-x)
  let g' : ℝ → ℝ := fun x => 4096 * Real.exp (-7 * x)
  have hanti : Antitone g := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hanti' : Antitone g' := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hi : IntegrableOn g (Ioi ((1 / 11 : ℝ) * 748)) := (integrableOn_exp_neg_Ioi _).const_mul 4096
  have hi' : IntegrableOn g' (Ioi ((1 / 11 : ℝ) * 638)) :=
    (integrableOn_exp_mul_Ioi (a := -7) (by norm_num) _).const_mul 4096
  have hg : ∀ x ∈ Ioi ((1 / 11 : ℝ) * 748), ‖stripTriple a b c (x : ℂ)‖ ≤ g x := by
    intro x hx
    have hxp : 0 ≤ x := by have : (1 / 11 : ℝ) * 748 < x := hx; linarith
    exact triple_right ha hb hc (by norm_num) (by simpa using hxp)
  have hg' : ∀ x ∈ Ioi ((1 / 11 : ℝ) * 638), ‖stripTriple a b c ((-x : ℝ) : ℂ)‖ ≤ g' x := by
    intro x hx
    have hxp : 0 ≤ x := by have : (1 / 11 : ℝ) * 638 < x := hx; linarith
    have h := triple_left ha hb hc (z := ((-x : ℝ) : ℂ)) (by norm_num) (by simpa using hxp)
    simpa [g', mul_neg, neg_mul] using h
  have he := finite_error (triple_stripBound ha hb hc) (by norm_num) (s := 1 / 11) (by norm_num)
    (hanti.antitoneOn _) hi hg (hanti'.antitoneOn _) hi' hg'
  rw [hr, majorant_integral] at he
  have hT : (1 / 11 : ℝ) * 748 = 68 := by norm_num
  have hT' : (1 / 11 : ℝ) * 638 = 58 := by norm_num
  simp only [Nat.cast_ofNat, hT, hT'] at he
  have hG : ∫ x in Ioi (68 : ℝ), g x = 4096 * Real.exp (-68) := by
    unfold g
    rw [integral_const_mul, integral_exp_neg_Ioi]
  have hG' : ∫ x in Ioi (58 : ℝ), g' x = 4096 * Real.exp (-406) / 7 := by
    unfold g'
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
    norm_num
    ring
  rw [hG,hG'] at he
  have hexp (n : ℕ) : (2.7 : ℝ) ^ n ≤ Real.exp n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
  have hbig : (2.7 : ℝ) ^ 69 ≤ Real.exp (2 * Real.pi * 1 / (1 / 11)) :=
    (hexp 69).trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d4]))
  have hA : 2 * 8192 / (Real.exp (2 * Real.pi * 1 / (1 / 11)) - 1) ≤ 5e-25 := by
    have hh : 0 < Real.exp (2 * Real.pi * 1 / (1 / 11)) - 1 := by
      have : (1 : ℝ) < 2.7 ^ 69 := by norm_num
      linarith
    rw [div_le_iff₀ hh]
    norm_num at hbig ⊢
    linarith
  have hB : 4096 * Real.exp (-68) ≤ 1e-25 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hh := hexp 68
    norm_num at hh ⊢
    linarith
  have hC : 4096 * Real.exp (-406) / 7 ≤ 1e-25 := by
    have hm : Real.exp (-406) ≤ Real.exp (-68) := Real.exp_le_exp.mpr (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 4096 by norm_num)]
  exact he.trans (by linarith)

end
end QED.FourLoop.MuonTau
end
