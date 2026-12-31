module

public import QED.FourLoop.MuonTau.IaStrip
public import QED.FourLoop.MuonTau.PolarizationGrowth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Outer trapezoid bound for a one- and a two-loop insertion -/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Asymptotics
open QED.TotalProof.LeptonInt QED.Quadrature.Strip
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

/-- The holomorphic ordered product of the two insertions and the logistic photon weight. -/
def stripPair (a b : ℝ) (z : ℂ) : ℂ := logisticWeight z * stripInsertion spectralWeightTwo a z *
  stripInsertion spectralWeightFour b z

private theorem pair_weight_bound {z : ℂ} (hz : |z.im| ≤ 6 / 5) :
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

private theorem pair_diff (a b : ℝ) {z : ℂ} (hz : |z.im| < 6 / 5) :
    DifferentiableAt ℂ (stripPair a b) z := by
  have h : (1 + exp z) ≠ 0 := by
    intro h0
    have hb := pair_weight_bound hz.le
    rw [h0, norm_zero] at hb
    linarith [Real.exp_pos z.re]
  have hw : DifferentiableAt ℂ logisticWeight z := by
    unfold logisticWeight
    exact differentiable_exp.differentiableAt.div (by fun_prop) (pow_ne_zero _ h)
  unfold stripPair
  exact (hw.mul (stripInsertion_differentiable spectralWeightTwo_integrable a hz)).mul
    (stripInsertion_differentiable spectralWeightFour_integrable b hz)

private theorem photon_argument_le {y p : ℝ} (hy : y ∈ Icc 0 1) :
    y ^ 2 * (logistic p ^ 2 / (1 - logistic p)) ≤ Real.exp (2*p) ∧
    y ^ 2 * (logistic p ^ 2 / (1 - logistic p)) ≤ Real.exp p := by
  have hx := logistic_mem p
  have h : y ^ 2 ≤ 1 := pow_le_one₀ hy.1 hy.2
  have he : logistic p ^ 2 / (1 - logistic p) = Real.exp p ^ 2 / (1 + Real.exp p) := by
    rw [logistic_one_sub]
    unfold logistic
    field_simp
  rw [he]
  have h0 : 0 ≤ Real.exp p ^ 2 / (1 + Real.exp p) := by positivity
  have h1 := mul_le_of_le_one_left h0 h
  constructor
  · refine h1.trans ?_
    rw [show Real.exp (2*p) = Real.exp p ^ 2 by simpa using Real.exp_nat_mul p 2]
    exact div_le_self (by positivity) (by linarith [Real.exp_pos p])
  · refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos p]

private theorem p_left {a p : ℝ} (ha : a ∈ Icc 0 1) : bubble a (logistic p) ≤ Real.exp (2*p) := by
  have hw : 0 < 1 - logistic p := by linarith [(logistic_mem p).2]
  have h := piHatTwo_le_div (show 0 ≤ a^2*(logistic p ^ 2/(1-logistic p)) by positivity)
  unfold bubble
  linarith [(photon_argument_le (p := p) ha).1, Real.exp_pos (2*p)]

private theorem p_right {a p : ℝ} (ha : a ∈ Icc 0 1) (hp : 0 ≤ p) : bubble a (logistic p) ≤ Real.exp (p/2) := by
  have hw : 0 < 1 - logistic p := by linarith [(logistic_mem p).2]
  have h := piHatTwo_le_log (show 0 ≤ a^2*(logistic p ^ 2/(1-logistic p)) by positivity)
  have hh : Real.log (1 + a^2*(logistic p ^ 2/(1-logistic p))) ≤ Real.log (1 + Real.exp p) :=
    Real.log_le_log (by positivity) (by linarith [(photon_argument_le (p := p) ha).2])
  have hl : Real.log (1 + Real.exp p) ≤ 1 + p := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have he : 1 ≤ Real.exp p := by simpa using Real.exp_le_exp.mpr hp
    nlinarith [Real.exp_one_gt_two, mul_nonneg (sub_nonneg.2 he) (sub_nonneg.2 Real.exp_one_gt_two.le)]
  unfold bubble
  linarith [Real.add_one_le_exp (p/2)]

private theorem q_left {a p : ℝ} (ha : a ∈ Icc 0 1) : polarization a (logistic p) ≤ Real.exp (2*p) := by
  unfold polarization
  have hw : 0 < 1 - logistic p := by linarith [(logistic_mem p).2]
  exact (piHatFour_le_linear (by positivity)).trans (photon_argument_le ha).1

private theorem q_right {a p : ℝ} (ha : a ∈ Icc 0 1) : polarization a (logistic p) ≤ 768 * Real.exp (p/4) := by
  unfold polarization
  have hw : 0 < 1 - logistic p := by linarith [(logistic_mem p).2]
  refine (piHatFour_le_quarter (by positivity)).trans ?_
  rw [show Real.exp (p/4) = Real.exp p ^ (1/4:ℝ) by rw [Real.rpow_def_of_pos (Real.exp_pos p), Real.log_exp]; congr 1; ring]
  gcongr
  exact (photon_argument_le ha).2

private theorem pair_bound {a b : ℝ} {z : ℂ} (hz : |z.im| ≤ 6 / 5) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hp : bubble a (logistic z.re) ≤ P)
    (hq : polarization b (logistic z.re) ≤ Q) :
    ‖stripPair a b z‖ ≤ 1024 * (Real.exp z.re / (1 + Real.exp z.re)^3) * P * Q := by
  have hw : ‖logisticWeight z‖ ≤ 64 * (Real.exp z.re / (1 + Real.exp z.re)^3) := by
    unfold logisticWeight
    rw [norm_div, norm_exp, norm_pow]
    calc _ ≤ Real.exp z.re / ((1 + Real.exp z.re)/4)^3 := by gcongr; exact pair_weight_bound hz
      _ = _ := by field_simp; ring
  unfold stripPair
  simp only [norm_mul]
  calc
    _ ≤ (64 * (Real.exp z.re / (1 + Real.exp z.re)^3)) * (4*P) * (4*Q) := by
      exact mul_le_mul (mul_le_mul hw ((norm_stripTwo_le a hz).trans (mul_le_mul_of_nonneg_left hp (by norm_num)))
        (norm_nonneg _) (by positivity)) ((norm_stripFour_le b hz).trans (mul_le_mul_of_nonneg_left hq (by norm_num)))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem pair_left {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    {z : ℂ} (hz : |z.im| ≤ 6 / 5) (hp : z.re ≤ 0) :
    ‖stripPair a b z‖ ≤ 1048576 * Real.exp (5*z.re) := by
  refine (pair_bound hz (by positivity) (by positivity) (p_left ha) (q_left hb)).trans ?_
  have h : Real.exp z.re / (1 + Real.exp z.re)^3 ≤ Real.exp z.re :=
    div_le_self (by positivity) (one_le_pow₀ (by linarith [Real.exp_pos z.re]))
  calc 1024 * (Real.exp z.re/(1+Real.exp z.re)^3) * Real.exp (2*z.re) * Real.exp (2*z.re)
      ≤ 1024 * Real.exp z.re * Real.exp (2*z.re) * Real.exp (2*z.re) := by gcongr
    _ = 1024 * Real.exp (5*z.re) := by
      rw [show 1024 * Real.exp z.re * Real.exp (2*z.re) * Real.exp (2*z.re) =
        1024 * (Real.exp z.re * Real.exp (2*z.re) * Real.exp (2*z.re)) by ring,
        ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by gcongr; norm_num

private theorem pair_right {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    {z : ℂ} (hz : |z.im| ≤ 6 / 5) (hp : 0 ≤ z.re) :
    ‖stripPair a b z‖ ≤ 1048576 * Real.exp (-z.re) := by
  refine (pair_bound hz (by positivity) (by positivity) (p_right ha hp) (q_right hb)).trans ?_
  have h1 : Real.exp z.re / (1 + Real.exp z.re)^3 ≤ Real.exp (-2*z.re) := by
    calc _ ≤ Real.exp z.re / Real.exp z.re ^ 3 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; ring
  calc 1024 * (Real.exp z.re/(1+Real.exp z.re)^3) * Real.exp (z.re/2) * (768*Real.exp (z.re/4))
      ≤ 1024 * Real.exp (-2*z.re) * Real.exp (z.re/2) * (768 * Real.exp (z.re/4)) := by gcongr
    _ = (1024*768) * Real.exp (-(5/4)*z.re) := by
      rw [show 1024 * Real.exp (-2*z.re) * Real.exp (z.re/2) * (768 * Real.exp (z.re/4)) =
        (1024*768) * (Real.exp (-2*z.re) * Real.exp (z.re/2) * Real.exp (z.re/4)) by ring,
        ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by gcongr <;> linarith

/-- The strip majorant for the ordered one- and two-loop product. -/
def pairMajorant (p : ℝ) : ℝ := 256 * tripleMajorant p

/-- The ordered product satisfies the strip hypotheses with width one. -/
theorem pair_stripBound {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    StripBound (stripPair a b) 1 pairMajorant where
  nonneg := by norm_num
  cont := fun z hz => (pair_diff a b (by change |z.im| ≤ 1 at hz; linarith)).continuousAt.continuousWithinAt
  diff := fun z hz => (pair_diff a b (by change |z.im| < 1 at hz; linarith)).differentiableWithinAt
  bound := by
    intro z hz
    have hz' : |z.im| ≤ 6/5 := by linarith
    unfold pairMajorant tripleMajorant
    rw [← mul_assoc]; norm_num
    rcases le_total z.re 0 with h | h
    · rw [abs_of_nonpos h, neg_neg]
      exact (pair_left ha hb hz' h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    · rw [abs_of_nonneg h]
      exact pair_right ha hb hz' h
  integrable := by
    have h : (1:ℝ) ∈ Icc 0 1 := by norm_num
    exact (triple_stripBound h h h).integrable.const_mul 256
  decay := by
    have h : (1:ℝ) ∈ Icc 0 1 := by norm_num
    obtain ⟨b,hb,h⟩ := (triple_stripBound h h h).decay
    exact ⟨b,hb,h.const_mul_left 256⟩

private theorem pair_majorant_integral : ∫ p : ℝ, pairMajorant p = 2097152 := by
  have h : (1:ℝ) ∈ Icc 0 1 := by norm_num
  rw [← integral_add_compl measurableSet_Iic (pair_stripBound h h).integrable, compl_Iic]
  have h1 : ∫ p in Iic (0:ℝ), pairMajorant p = 1048576 := by
    rw [show (∫ p in Iic (0:ℝ), pairMajorant p) = ∫ p in Iic (0:ℝ), 1048576 * Real.exp p by
      refine setIntegral_congr_fun measurableSet_Iic fun p hp => ?_
      unfold pairMajorant tripleMajorant
      rw [abs_of_nonpos hp, neg_neg, ← mul_assoc]
      norm_num, integral_const_mul, integral_exp_Iic_zero, mul_one]
  have h2 : ∫ p in Ioi (0:ℝ), pairMajorant p = 1048576 := by
    rw [show (∫ p in Ioi (0:ℝ), pairMajorant p) = ∫ p in Ioi (0:ℝ), 1048576 * Real.exp (-p) by
      refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
      unfold pairMajorant tripleMajorant
      rw [abs_of_nonneg hp.le, ← mul_assoc]
      norm_num, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [h1,h2]
  norm_num

/-- The exact real ordered product is the restriction of the complex lift. -/
theorem stripPair_real (a b p : ℝ) : stripPair a b (p : ℂ) = Complex.ofReal
    (logistic p * (1-logistic p) * ((1-logistic p)*bubble a (logistic p)*polarization b (logistic p))) := by
  unfold stripPair logisticWeight
  rw [stripInsertion_two_real, stripInsertion_four_real, logistic_one_sub]
  unfold logistic
  rw [← ofReal_exp]
  push_cast
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- Absolute outer-grid error for one one-loop and one two-loop insertion. -/
theorem pair_rule_error {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    ‖finiteRule (stripPair a b) (1/11) 638 748 -
      Complex.ofReal (∫ x in (0:ℝ)..1, (1-x)*bubble a x*polarization b x)‖ ≤ 2e-23 := by
  have hr : (∫ p : ℝ, stripPair a b (p : ℂ)) =
      Complex.ofReal (∫ x in (0:ℝ)..1, (1-x)*bubble a x*polarization b x) := by
    rw [integral_logistic, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ (stripPair_real a b))
  let g : ℝ → ℝ := fun x => 1048576 * Real.exp (-x)
  let g' : ℝ → ℝ := fun x => 1048576 * Real.exp (-5*x)
  have hanti : Antitone g := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hanti' : Antitone g' := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hi : IntegrableOn g (Ioi ((1/11:ℝ)*748)) := (integrableOn_exp_neg_Ioi _).const_mul _
  have hi' : IntegrableOn g' (Ioi ((1/11:ℝ)*638)) := (integrableOn_exp_mul_Ioi (a := -5) (by norm_num) _).const_mul _
  have hg : ∀ x ∈ Ioi ((1/11:ℝ)*748), ‖stripPair a b (x:ℂ)‖ ≤ g x := by
    intro x hx
    have hxp : 0 ≤ x := by have : (1/11:ℝ)*748 < x := hx; linarith
    exact pair_right ha hb (by norm_num) (by simpa using hxp)
  have hg' : ∀ x ∈ Ioi ((1/11:ℝ)*638), ‖stripPair a b ((-x:ℝ):ℂ)‖ ≤ g' x := by
    intro x hx
    have hxp : 0 ≤ x := by have : (1/11:ℝ)*638 < x := hx; linarith
    simpa [g', mul_neg, neg_mul] using pair_left ha hb (z := ((-x:ℝ):ℂ)) (by norm_num) (by simpa using hxp)
  have he := finite_error (pair_stripBound ha hb) (by norm_num) (s := 1/11) (by norm_num)
    (hanti.antitoneOn _) hi hg (hanti'.antitoneOn _) hi' hg'
  rw [hr, pair_majorant_integral] at he
  have hT : (1/11:ℝ)*748 = 68 := by norm_num
  have hT' : (1/11:ℝ)*638 = 58 := by norm_num
  simp only [Nat.cast_ofNat,hT,hT'] at he
  have hG : ∫ x in Ioi (68:ℝ), g x = 1048576 * Real.exp (-68) := by
    unfold g
    rw [integral_const_mul,integral_exp_neg_Ioi]
  have hG' : ∫ x in Ioi (58:ℝ), g' x = 1048576 * Real.exp (-290) / 5 := by
    unfold g'
    rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
    norm_num
    ring
  rw [hG,hG'] at he
  have hexp (n:ℕ) : (2.7:ℝ)^n ≤ Real.exp n := by
    rw [← mul_one (n:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
  have hbig : (2.7:ℝ)^69 ≤ Real.exp (2*Real.pi*1/(1/11)) :=
    (hexp 69).trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d4]))
  have hA : 2*2097152/(Real.exp (2*Real.pi*1/(1/11))-1) ≤ 1e-23 := by
    have hh : 0 < Real.exp (2*Real.pi*1/(1/11))-1 := by
      have : (1:ℝ) < 2.7^69 := by norm_num
      linarith
    rw [div_le_iff₀ hh]
    norm_num at hbig ⊢
    linarith
  have hB : 1048576*Real.exp (-68) ≤ 5e-24 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h := hexp 68
    norm_num at h ⊢
    linarith
  have hC : 1048576*Real.exp (-290)/5 ≤ 1e-24 := by
    have hm : Real.exp (-290) ≤ Real.exp (-68) := Real.exp_le_exp.mpr (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 1048576 by norm_num)]
  exact he.trans (by linarith)

end
end QED.FourLoop.MuonTau
end
