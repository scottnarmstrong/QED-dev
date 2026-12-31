module

public import QED.FourLoop.MuonTau.ComplexSpectral
public import QED.Quadrature.StripBudget
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The inner trapezoid error for the two-loop spectral integral -/

@[expose] public section

open Complex Set MeasureTheory Filter Topology Asymptotics
open QED.Quadrature.Strip
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

/-- The normalized two-loop spectral integrand after transforming the velocity. -/
def innerFour (u : ℝ) (z : ℂ) : ℂ :=
    let v := velocityC z
    2 * v * complexRho z / (4 + (u:ℂ) * (1-v^2)) * v * complementC z

private theorem inner_den {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    4 ≤ ‖4 + (u:ℂ)*(1-(velocityC z)^2)‖ := by
  have hv := (velocityC_bounds hz).1.le
  have h1 : ((velocityC z)^2).re ≤ 1 :=
    (re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv)
  calc
    (4:ℝ) ≤ (4 + (u:ℂ)*(1-(velocityC z)^2)).re := by
        simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, one_re]
        norm_num
        nlinarith [mul_nonneg hu (sub_nonneg.mpr h1)]
    _ ≤ _ := re_le_norm _

private theorem inner_diff {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    DifferentiableAt ℂ (innerFour u) z := by
  have hv := velocityC_diff hz
  have hw := complementC_diff hz
  have hr := complexRho_diff hz
  have hD : 4 + (u:ℂ)*(1-(velocityC z)^2) ≠ 0 := by
    intro h
    have hh := inner_den hu hz
    rw [h,norm_zero] at hh
    norm_num at hh
  unfold innerFour
  dsimp only
  fun_prop

private theorem inner_bound {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    ‖innerFour u z‖ ≤ 1000*(1+|z.re|)^2 * ‖velocityC z‖^2 * ‖complementC z‖ := by
  unfold innerFour
  simp only [norm_mul,norm_div]
  rw [show ‖(2:ℂ)‖=2 by norm_num]
  have h1 := complexRho_bound hz
  have h2 := inner_den hu hz
  have hD : 0 < ‖4 + (u:ℂ)*(1-(velocityC z)^2)‖ := by linarith
  calc
    _ ≤ (2*‖velocityC z‖*(2000*(1+|z.re|)^2)/4)*‖velocityC z‖*‖complementC z‖ := by
      gcongr
    _ = _ := by ring

private theorem inner_left {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    ‖innerFour u z‖ ≤ 1000*(1+|z.re|)^2*Real.exp (2*z.re) := by
  have hv := (velocityC_bounds hz).2
  have hw := (complementC_bounds hz).1.le
  refine (inner_bound hu hz).trans ?_
  calc _ ≤ 1000*(1+|z.re|)^2*Real.exp z.re ^ 2 * 1 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

private theorem inner_right {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    ‖innerFour u z‖ ≤ 1000*(1+|z.re|)^2*Real.exp (-z.re) := by
  have hv := (velocityC_bounds hz).1.le
  have hw := (complementC_bounds hz).2
  refine (inner_bound hu hz).trans ?_
  calc _ ≤ 1000*(1+|z.re|)^2*1^2*Real.exp (-z.re) := by gcongr
    _ = _ := by ring

/-- An exponentially decaying majorant sufficient for the strip integral. -/
def innerMajorant (p : ℝ) : ℝ := 16000*Real.exp (-|p|/2)

private theorem square_exp {t : ℝ} (ht : 0 ≤ t) : (1+t)^2 ≤ 16*Real.exp (t/2) := by
  have h := Real.add_one_le_exp (t/4)
  have h1 : 1+t ≤ 4*Real.exp (t/4) := by linarith
  calc _ ≤ (4*Real.exp (t/4))^2 := pow_le_pow_left₀ (by linarith) h1 2
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; norm_num; ring

private theorem inner_majorizes {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    ‖innerFour u z‖ ≤ innerMajorant z.re := by
  have h := square_exp (abs_nonneg z.re)
  have hh : ‖innerFour u z‖ ≤ 1000*(1+|z.re|)^2*Real.exp (-|z.re|) := by
    rcases le_total z.re 0 with hp|hp
    · rw [abs_of_nonpos hp,neg_neg]
      refine (inner_left hu hz).trans ?_
      rw [abs_of_nonpos hp]
      gcongr
      linarith
    · rw [abs_of_nonneg hp]
      simpa [abs_of_nonneg hp] using inner_right hu hz
  refine hh.trans ?_
  unfold innerMajorant
  calc _ ≤ 1000*(16*Real.exp (|z.re|/2))*Real.exp (-|z.re|) := by gcongr
    _ = _ := by
      rw [show 1000*(16*Real.exp (|z.re|/2))*Real.exp (-|z.re|) =
        16000*(Real.exp (|z.re|/2)*Real.exp (-|z.re|)) by ring, ← Real.exp_add]
      congr 2
      ring

private theorem inner_majorant_integrable : Integrable innerMajorant := by
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · refine ((integrableOn_exp_mul_Iic (a := 1/2) (by norm_num) 0).const_mul 16000).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    unfold innerMajorant
    rw [abs_of_nonpos hx,neg_neg]
    ring
  · refine ((integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) 0).const_mul 16000).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold innerMajorant
    rw [abs_of_nonneg hx.le]
    ring

private theorem inner_majorant_integral : ∫ x:ℝ, innerMajorant x = 64000 := by
  rw [← integral_add_compl measurableSet_Iic inner_majorant_integrable,compl_Iic]
  have h1 : (∫ x in Iic (0:ℝ), innerMajorant x) = 32000 := by
    rw [show (∫ x in Iic (0:ℝ), innerMajorant x) = ∫ x in Iic (0:ℝ), 16000*Real.exp ((1/2)*x) by
      refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
      unfold innerMajorant
      rw [abs_of_nonpos hx,neg_neg]
      ring,
      integral_const_mul,integral_exp_mul_Iic (by norm_num)]
    norm_num
  have h2 : (∫ x in Ioi (0:ℝ), innerMajorant x) = 32000 := by
    rw [show (∫ x in Ioi (0:ℝ), innerMajorant x) = ∫ x in Ioi (0:ℝ), 16000*Real.exp ((-1/2)*x) by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      unfold innerMajorant
      rw [abs_of_nonneg hx.le]
      ring,
      integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
    norm_num
  rw [h1,h2]
  norm_num

private theorem inner_majorant_decay : ∃ b:ℝ, 1<b ∧ innerMajorant =O[cocompact ℝ] fun x => |x|^(-b) := by
  refine ⟨2,by norm_num,Asymptotics.IsBigO.of_bound 128000 ?_⟩
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop 1] with x hx
  rw [Real.norm_eq_abs] at hx
  have hpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ |x|/2 by positivity)
  unfold innerMajorant
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg (abs_nonneg x),
    Real.norm_of_nonneg (by positivity),show -|x|/2=-(|x|/2) by ring,Real.exp_neg,
    ← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity),Real.rpow_two]
  have h' : |x|^2 ≤ 8*Real.exp (|x|/2) := by nlinarith [abs_nonneg x]
  calc 16000*|x|^2 ≤ 16000*(8*Real.exp (|x|/2)) := mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = _ := by ring

/-- The normalized spectral integral satisfies the full strip hypotheses at half-width `3/2`. -/
theorem innerFour_stripBound {u : ℝ} (hu : 0 ≤ u) : StripBound (innerFour u) (3/2) innerMajorant where
  nonneg := by norm_num
  cont := fun z hz => (inner_diff hu (by unfold innerStrip; change |z.im|≤3/2 at hz; linarith)).continuousAt.continuousWithinAt
  diff := fun z hz => (inner_diff hu (by unfold innerStrip; change |z.im|<3/2 at hz; linarith)).differentiableWithinAt
  bound := fun z hz => inner_majorizes hu (by unfold innerStrip; linarith)
  integrable := inner_majorant_integrable
  decay := inner_majorant_decay

private theorem square_tail {T x : ℝ} (hT : 3 ≤ T) (hx : T ≤ x) :
    (1+x)^2 ≤ (1+T)^2 * Real.exp ((x-T)/2) := by
  have h := Real.add_one_le_exp ((x-T)/4)
  have h1 : 1+x ≤ (1+T)*(1+(x-T)/4) := by
    nlinarith [mul_nonneg (show 0 ≤ T-3 by linarith) (sub_nonneg.mpr hx)]
  have h2 : 1+x ≤ (1+T)*Real.exp ((x-T)/4) := h1.trans (mul_le_mul_of_nonneg_left (by simpa [add_comm] using h) (by linarith))
  calc _ ≤ ((1+T)*Real.exp ((x-T)/4))^2 := pow_le_pow_left₀ (by linarith) h2 2
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; congr 2; norm_num; ring

/-- The inner strip lift restricts to the exact normalized real spectral integrand. -/
theorem innerFour_real (u p : ℝ) : innerFour u (p:ℂ) = Complex.ofReal
    (let v := logistic p; v*(1-v)*(2*v*ThreeLoop.ksRhoFour v/(4+u*(1-v^2)))) := by
  unfold innerFour
  dsimp only
  rw [velocityC_real,complexRho_real,complementC_real]
  push_cast
  ring

private theorem innerFinite_error {f : ℂ → ℂ} (hstrip : StripBound f (3/2) innerMajorant)
    (hleft : ∀ z, innerStrip z → ‖f z‖ ≤ 1000*(1+|z.re|)^2*Real.exp (2*z.re))
    (hright : ∀ z, innerStrip z → ‖f z‖ ≤ 1000*(1+|z.re|)^2*Real.exp (-z.re)) :
    ‖finiteRule f (1/7) 252 504 - ∫ p:ℝ, f (p:ℂ)‖ ≤ 2e-23 := by
  let g : ℝ → ℝ := fun x => (1000*(1+72)^2*Real.exp (-72/2))*Real.exp (-x/2)
  let g' : ℝ → ℝ := fun x => (1000*(1+36)^2*Real.exp (-36/2))*Real.exp (-3*x/2)
  have hanti : Antitone g := fun x y hxy => by
    unfold g
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hanti' : Antitone g' := fun x y hxy => by
    unfold g'
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hi : IntegrableOn g (Ioi ((1/7:ℝ)*504)) := by
    have h := (integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) ((1/7:ℝ)*504)).const_mul
      (1000*(1+72)^2*Real.exp (-72/2))
    refine h.congr ?_
    filter_upwards [] with x
    unfold g
    congr 2
    ring
  have hi' : IntegrableOn g' (Ioi ((1/7:ℝ)*252)) := by
    have h := (integrableOn_exp_mul_Ioi (a := -3/2) (by norm_num) ((1/7:ℝ)*252)).const_mul
      (1000*(1+36)^2*Real.exp (-36/2))
    refine h.congr ?_
    filter_upwards [] with x
    unfold g'
    congr 2
    ring
  have hg : ∀ x ∈ Ioi ((1/7:ℝ)*504), ‖f (x:ℂ)‖ ≤ g x := by
    intro x hx
    have hx' : (72:ℝ) ≤ x := by change (1/7:ℝ)*504 < x at hx; linarith
    have hx0 : 0 ≤ x := by linarith
    have hh := hright (x:ℂ) (by unfold innerStrip; norm_num)
    simp only [ofReal_re, abs_of_nonneg hx0] at hh
    refine hh.trans ?_
    unfold g
    calc
      1000*(1+x)^2*Real.exp (-x) ≤ 1000*((1+72)^2*Real.exp ((x-72)/2))*Real.exp (-x) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (square_tail (by norm_num) hx') (by norm_num)) (Real.exp_pos _).le
      _ = _ := by
        rw [show 1000*((1+72)^2*Real.exp ((x-72)/2))*Real.exp (-x) =
          (1000*(1+72)^2)*(Real.exp ((x-72)/2)*Real.exp (-x)) by ring, ← Real.exp_add]
        rw [show (x-72)/2 + -x = -72/2 + -x/2 by ring, Real.exp_add]
        ring
  have hg' : ∀ x ∈ Ioi ((1/7:ℝ)*252), ‖f ((-x:ℝ):ℂ)‖ ≤ g' x := by
    intro x hx
    have hx' : (36:ℝ) ≤ x := by change (1/7:ℝ)*252 < x at hx; linarith
    have hx0 : 0 ≤ x := by linarith
    have hh := hleft ((-x:ℝ):ℂ) (by unfold innerStrip; norm_num)
    simp only [ofReal_re,abs_neg,abs_of_nonneg hx0] at hh
    refine hh.trans ?_
    unfold g'
    calc
      1000*(1+x)^2*Real.exp (2*(-x)) ≤ 1000*((1+36)^2*Real.exp ((x-36)/2))*Real.exp (2*(-x)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (square_tail (by norm_num) hx') (by norm_num)) (Real.exp_pos _).le
      _ = _ := by
        rw [show 1000*((1+36)^2*Real.exp ((x-36)/2))*Real.exp (2*(-x)) =
          (1000*(1+36)^2)*(Real.exp ((x-36)/2)*Real.exp (2*(-x))) by ring, ← Real.exp_add]
        rw [show (x-36)/2 + 2*(-x) = -36/2 + -3*x/2 by ring, Real.exp_add]
        ring
  have h := finite_error hstrip (by norm_num) (s := 1/7) (by norm_num)
    (hanti.antitoneOn _) hi hg (hanti'.antitoneOn _) hi' hg'
  rw [inner_majorant_integral] at h
  have hT : (1/7:ℝ)*504 = 72 := by norm_num
  have hT' : (1/7:ℝ)*252 = 36 := by norm_num
  simp only [Nat.cast_ofNat,hT,hT'] at h
  have hG : (∫ x in Ioi (72:ℝ), g x) = 2000*(1+72)^2*Real.exp (-72) := by
    unfold g
    have he : (fun x:ℝ => Real.exp (-x/2)) = fun x => Real.exp ((-1/2)*x) := by funext x; congr 1; ring
    rw [show (∫ x in Ioi (72:ℝ), 1000*(1+72)^2*Real.exp (-72/2)*Real.exp (-x/2)) = ∫ x in Ioi (72:ℝ), 1000*(1+72)^2*Real.exp (-72/2)*Real.exp ((-1/2)*x) by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [show -x/2 = (-1/2)*x by ring]]
    rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
    norm_num
    rw [show Real.exp (-72:ℝ) = Real.exp (-36)*Real.exp (-36) by rw [← Real.exp_add]; norm_num]
    ring
  have hG' : (∫ x in Ioi (36:ℝ), g' x) = (2000/3)*(1+36)^2*Real.exp (-72) := by
    unfold g'
    have he : (fun x:ℝ => Real.exp (-3*x/2)) = fun x => Real.exp ((-3/2)*x) := by funext x; congr 1; ring
    rw [show (∫ x in Ioi (36:ℝ), 1000*(1+36)^2*Real.exp (-36/2)*Real.exp (-3*x/2)) = ∫ x in Ioi (36:ℝ), 1000*(1+36)^2*Real.exp (-36/2)*Real.exp ((-3/2)*x) by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [show -3*x/2 = (-3/2)*x by ring]]
    rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
    norm_num
    rw [show Real.exp (-72:ℝ) = Real.exp (-18)*Real.exp (-54) by rw [← Real.exp_add]; norm_num]
    ring
  rw [hG,hG'] at h
  have hexp (n:ℕ) : (2.718:ℝ)^n ≤ Real.exp n := by
    rw [← mul_one (n:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
  have hbig : (2.718:ℝ)^65 ≤ Real.exp (2*Real.pi*(3/2)/(1/7)) :=
    (hexp 65).trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d4]))
  have hA : 2*64000/(Real.exp (2*Real.pi*(3/2)/(1/7))-1) ≤ 1e-23 := by
    have hpos : 0 < Real.exp (2*Real.pi*(3/2)/(1/7))-1 := by
      have : (1:ℝ) < 2.718^65 := by norm_num
      linarith
    rw [div_le_iff₀ hpos]
    norm_num at hbig ⊢
    linarith
  have hB : 2000*(1+72)^2*Real.exp (-72) ≤ 1e-24 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have hh := hexp 72
    norm_num at hh ⊢
    linarith
  have hC : (2000/3)*(1+36)^2*Real.exp (-72) ≤ 1e-25 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have hh := hexp 72
    norm_num at hh ⊢
    linarith
  exact h.trans (by linarith)

/-- A uniform strip error at any nonnegative squared photon argument. -/
theorem innerFour_finite_error {u : ℝ} (hu : 0 ≤ u) :
    ‖finiteRule (innerFour u) (1/7) 252 504 - ∫ p:ℝ, innerFour u (p:ℂ)‖ ≤ 2e-23 :=
  innerFinite_error (innerFour_stripBound hu) (fun z hz => inner_left hu hz) (fun z hz => inner_right hu hz)

/-- The real summand in the normalized spectral rule. -/
def innerQNode (u : ℝ) (j : ℤ) : ℝ :=
  let v := logistic ((j : ℝ)/7)
  (2*v^2/(7*(1+v))*ThreeLoop.ksRhoFour v) / (4/((1-v)*(1+v))+u)

/-- The finite real inner rule for the normalized two-loop insertion. -/
def innerQRule (u : ℝ) : ℝ := ∑ j ∈ Finset.Icc (-252 : ℤ) 504, innerQNode u j

private theorem innerQRule_cast {u : ℝ} (hu : 0 ≤ u) :
    Complex.ofReal (innerQRule u) = finiteRule (innerFour u) (1/7) 252 504 := by
  rw [finiteRule_eq]
  unfold innerQRule
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (1/7:ℂ)*(j:ℂ) = (((j:ℝ)/7:ℝ):ℂ) by push_cast; ring, innerFour_real]
  unfold innerQNode
  push_cast
  let v := logistic ((j:ℝ)/7)
  have hv := logistic_mem ((j:ℝ)/7)
  have h1 : (1:ℂ)-(v:ℂ) ≠ 0 := by
    have h : 0 < 1-v := by linarith [hv.2]
    exact_mod_cast h.ne'
  have h2 : (1:ℂ)+(v:ℂ) ≠ 0 := by
    have h : 0 < 1+v := by linarith [hv.1]
    exact_mod_cast h.ne'
  have hd : (4:ℂ)+(u:ℂ)*(1-(v:ℂ)^2) ≠ 0 := by
    have h : 0 < 4+u*(1-v^2) := by nlinarith [mul_nonneg hu (show 0 ≤ 1-v^2 by nlinarith [hv.1,hv.2])]
    exact_mod_cast h.ne'
  have hd' : (4:ℂ)/((1-(v:ℂ))*(1+(v:ℂ)))+(u:ℂ) ≠ 0 := by
    have h : 0 < 4/((1-v)*(1+v))+u := by
      have h1' : 0 < 1-v := by linarith [hv.2]
      have h2' : 0 < 1+v := by linarith [hv.1]
      positivity
    exact_mod_cast h.ne'
  change (2*(v:ℂ)^2/(7*(1+(v:ℂ)))*(ThreeLoop.ksRhoFour v:ℂ))/(4/((1-(v:ℂ))*(1+(v:ℂ)))+(u:ℂ)) =
    (1/7:ℂ)*((v:ℂ)*(1-(v:ℂ))*(2*(v:ℂ)*(ThreeLoop.ksRhoFour v:ℂ)/(4+(u:ℂ)*(1-(v:ℂ)^2))))
  have he : (4:ℂ)-(v:ℂ)^2*(u:ℂ)+(u:ℂ) ≠ 0 := by
    convert hd using 1 <;> ring
  field_simp
  ring_nf
  field_simp
  ring

private theorem innerQ_integral {u : ℝ} (hu : 0 < u) :
    (∫ p:ℝ, innerFour u (p:ℂ)) = Complex.ofReal (ThreeLoop.piHatFour u / u) := by
  unfold ThreeLoop.piHatFour
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const, integral_logistic, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [innerFour_real]
  congr 1
  let v := logistic p
  have hv := logistic_mem p
  have h1 : 0 < 1-v^2 := by
    have hh : 0 < (1-v)*(1+v) := mul_pos (by linarith [hv.2]) (by linarith [hv.1])
    nlinarith
  have h2 : 0 < 4+u*(1-v^2) := by positivity
  have h3 : 0 < u+4/(1-v^2) := by positivity
  change v*(1-v)*(2*v*ThreeLoop.ksRhoFour v/(4+u*(1-v^2))) =
    v*(1-v)*(2*v/(1-v^2)*ThreeLoop.ksRhoFour v*(u/(u+4/(1-v^2)))*u⁻¹)
  field_simp
  ring

/-- Absolute error in the normalized real two-loop insertion. -/
theorem innerQRule_error {u : ℝ} (hu : 0 < u) :
    |innerQRule u - ThreeLoop.piHatFour u / u| ≤ 2e-23 := by
  have h := innerFour_finite_error hu.le
  rw [← innerQRule_cast hu.le, innerQ_integral hu, ← ofReal_sub,norm_real, Real.norm_eq_abs] at h
  exact h


/-- The normalized one-loop spectral integrand on the same inner strip. -/
def innerTwo (u : ℝ) (z : ℂ) : ℂ :=
    let v := velocityC z
    2 * v * (v*(3-v^2)/6) / (4 + (u:ℂ) * (1-v^2)) * v * complementC z

private theorem innerTwo_diff {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    DifferentiableAt ℂ (innerTwo u) z := by
  have hv := velocityC_diff hz
  have hw := complementC_diff hz
  have hD : 4 + (u:ℂ)*(1-(velocityC z)^2) ≠ 0 := by
    intro h
    have hh := inner_den hu hz
    rw [h,norm_zero] at hh
    norm_num at hh
  unfold innerTwo
  dsimp only
  fun_prop

private theorem innerTwo_bound {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    ‖innerTwo u z‖ ≤ 1000*(1+|z.re|)^2 * ‖velocityC z‖^2 * ‖complementC z‖ := by
  unfold innerTwo
  dsimp only
  simp only [norm_mul,norm_div]
  rw [show ‖(2:ℂ)‖=2 by norm_num, show ‖(6:ℂ)‖=6 by norm_num]
  have hv := (velocityC_bounds hz).1.le
  have hh : ‖(3:ℂ) - (velocityC z)^2‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, show ‖(3:ℂ)‖=3 by norm_num]
    nlinarith [sq_nonneg (‖velocityC z‖), norm_nonneg (velocityC z)]
  have h1 : ‖velocityC z‖ * ‖(3:ℂ)-(velocityC z)^2‖ / 6 ≤ 2000*(1+|z.re|)^2 := by
    calc _ ≤ (1:ℝ)*4/6 := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg z.re, sq_nonneg |z.re|]
  have h2 := inner_den hu hz
  have hD : 0 < ‖4 + (u:ℂ)*(1-(velocityC z)^2)‖ := by linarith
  calc
    _ ≤ (2*‖velocityC z‖*(2000*(1+|z.re|)^2)/4)*‖velocityC z‖*‖complementC z‖ := by
      gcongr
    _ = _ := by ring

private theorem innerTwo_left {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    ‖innerTwo u z‖ ≤ 1000*(1+|z.re|)^2*Real.exp (2*z.re) := by
  have hv := (velocityC_bounds hz).2
  have hw := (complementC_bounds hz).1.le
  refine (innerTwo_bound hu hz).trans ?_
  calc _ ≤ 1000*(1+|z.re|)^2*Real.exp z.re ^ 2 * 1 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

private theorem innerTwo_right {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    ‖innerTwo u z‖ ≤ 1000*(1+|z.re|)^2*Real.exp (-z.re) := by
  have hv := (velocityC_bounds hz).1.le
  have hw := (complementC_bounds hz).2
  refine (innerTwo_bound hu hz).trans ?_
  calc _ ≤ 1000*(1+|z.re|)^2*1^2*Real.exp (-z.re) := by gcongr
    _ = _ := by ring

private theorem innerTwo_majorizes {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : innerStrip z) :
    ‖innerTwo u z‖ ≤ innerMajorant z.re := by
  have h := square_exp (abs_nonneg z.re)
  have hh : ‖innerTwo u z‖ ≤ 1000*(1+|z.re|)^2*Real.exp (-|z.re|) := by
    rcases le_total z.re 0 with hp|hp
    · rw [abs_of_nonpos hp,neg_neg]
      refine (innerTwo_left hu hz).trans ?_
      rw [abs_of_nonpos hp]
      gcongr
      linarith
    · rw [abs_of_nonneg hp]
      simpa [abs_of_nonneg hp] using innerTwo_right hu hz
  refine hh.trans ?_
  unfold innerMajorant
  calc _ ≤ 1000*(16*Real.exp (|z.re|/2))*Real.exp (-|z.re|) := by gcongr
    _ = _ := by
      rw [show 1000*(16*Real.exp (|z.re|/2))*Real.exp (-|z.re|) =
        16000*(Real.exp (|z.re|/2)*Real.exp (-|z.re|)) by ring, ← Real.exp_add]
      congr 2
      ring

/-- The normalized spectral integral satisfies the full strip hypotheses at half-width `3/2`. -/
theorem innerTwo_stripBound {u : ℝ} (hu : 0 ≤ u) : StripBound (innerTwo u) (3/2) innerMajorant where
  nonneg := by norm_num
  cont := fun z hz => (innerTwo_diff hu (by unfold innerStrip; change |z.im|≤3/2 at hz; linarith)).continuousAt.continuousWithinAt
  diff := fun z hz => (innerTwo_diff hu (by unfold innerStrip; change |z.im|<3/2 at hz; linarith)).differentiableWithinAt
  bound := fun z hz => innerTwo_majorizes hu (by unfold innerStrip; linarith)
  integrable := inner_majorant_integrable
  decay := inner_majorant_decay

/-- The inner strip lift restricts to the exact normalized real one-loop integrand. -/
theorem innerTwo_real (u p : ℝ) : innerTwo u (p:ℂ) = Complex.ofReal
    (let v := logistic p; v*(1-v)*(2*v*(v*(3-v^2)/6)/(4+u*(1-v^2)))) := by
  unfold innerTwo
  dsimp only
  rw [velocityC_real,complementC_real]
  push_cast
  ring

/-- A uniform normalized one-loop quadrature error. -/
theorem innerTwo_finite_error {u : ℝ} (hu : 0 ≤ u) :
    ‖finiteRule (innerTwo u) (1/7) 252 504 - ∫ p:ℝ, innerTwo u (p:ℂ)‖ ≤ 2e-23 :=
  innerFinite_error (innerTwo_stripBound hu) (fun z hz => innerTwo_left hu hz) (fun z hz => innerTwo_right hu hz)

/-- The real summand in the normalized spectral rule. -/
def innerPNode (u : ℝ) (j : ℤ) : ℝ :=
  let v := logistic ((j : ℝ)/7)
  (2*v^2/(7*(1+v))*(v*(3-v^2)/6)) / (4/((1-v)*(1+v))+u)

/-- The finite real inner rule for the normalized one-loop insertion. -/
def innerPRule (u : ℝ) : ℝ := ∑ j ∈ Finset.Icc (-252 : ℤ) 504, innerPNode u j

private theorem innerPRule_cast {u : ℝ} (hu : 0 ≤ u) :
    Complex.ofReal (innerPRule u) = finiteRule (innerTwo u) (1/7) 252 504 := by
  rw [finiteRule_eq]
  unfold innerPRule
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (1/7:ℂ)*(j:ℂ) = (((j:ℝ)/7:ℝ):ℂ) by push_cast; ring, innerTwo_real]
  unfold innerPNode
  push_cast
  let v := logistic ((j:ℝ)/7)
  have hv := logistic_mem ((j:ℝ)/7)
  have h1 : (1:ℂ)-(v:ℂ) ≠ 0 := by
    have h : 0 < 1-v := by linarith [hv.2]
    exact_mod_cast h.ne'
  have h2 : (1:ℂ)+(v:ℂ) ≠ 0 := by
    have h : 0 < 1+v := by linarith [hv.1]
    exact_mod_cast h.ne'
  have hd : (4:ℂ)+(u:ℂ)*(1-(v:ℂ)^2) ≠ 0 := by
    have h : 0 < 4+u*(1-v^2) := by nlinarith [mul_nonneg hu (show 0 ≤ 1-v^2 by nlinarith [hv.1,hv.2])]
    exact_mod_cast h.ne'
  have hd' : (4:ℂ)/((1-(v:ℂ))*(1+(v:ℂ)))+(u:ℂ) ≠ 0 := by
    have h : 0 < 4/((1-v)*(1+v))+u := by
      have h1' : 0 < 1-v := by linarith [hv.2]
      have h2' : 0 < 1+v := by linarith [hv.1]
      positivity
    exact_mod_cast h.ne'
  change (2*(v:ℂ)^2/(7*(1+(v:ℂ)))*((v*(3-v^2)/6):ℂ))/(4/((1-(v:ℂ))*(1+(v:ℂ)))+(u:ℂ)) =
    (1/7:ℂ)*((v:ℂ)*(1-(v:ℂ))*(2*(v:ℂ)*((v*(3-v^2)/6):ℂ)/(4+(u:ℂ)*(1-(v:ℂ)^2))))
  have he : (4:ℂ)-(v:ℂ)^2*(u:ℂ)+(u:ℂ) ≠ 0 := by
    convert hd using 1 <;> ring
  field_simp
  ring_nf
  field_simp
  ring

private theorem innerP_integral {u : ℝ} (hu : 0 < u) :
    (∫ p:ℝ, innerTwo u (p:ℂ)) = Complex.ofReal (ThreeLoop.piHatTwo u / u) := by
  change (∫ p:ℝ, innerTwo u (p:ℂ)) = Complex.ofReal (QED.Chain.piHat u / u)
  rw [QED.Chain.piHat_eq_spectral (by linarith)]
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const, integral_logistic, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [innerTwo_real]
  congr 1
  let v := logistic p
  have hv := logistic_mem p
  have h1 : 0 < 1-v^2 := by
    have hh : 0 < (1-v)*(1+v) := mul_pos (by linarith [hv.2]) (by linarith [hv.1])
    nlinarith
  have h2 : 0 < 4+u*(1-v^2) := by positivity
  have h3 : 0 < u+4/(1-v^2) := by positivity
  change v*(1-v)*(2*v*(v*(3-v^2)/6)/(4+u*(1-v^2))) =
    v*(1-v)*(v^2*(1-v^2/3)/(1-v^2)*(u/(u+4/(1-v^2)))*u⁻¹)
  field_simp
  ring

/-- Absolute error in the normalized real one-loop insertion. -/
theorem innerPRule_error {u : ℝ} (hu : 0 < u) :
    |innerPRule u - ThreeLoop.piHatTwo u / u| ≤ 2e-23 := by
  have h := innerTwo_finite_error hu.le
  rw [← innerPRule_cast hu.le, innerP_integral hu, ← ofReal_sub,norm_real, Real.norm_eq_abs] at h
  exact h

end
end QED.FourLoop.MuonTau
end
