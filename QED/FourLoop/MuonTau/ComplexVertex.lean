module

public import QED.FourLoop.MuonTau.ComplexSpectral
public import QED.TotalProof.LeptonNumKernel
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Ring

/-! # Holomorphic continuation of the signed vertex kernel -/

@[expose] public section

open Complex Set QED.TotalProof.VPNum QED.Polylog

namespace QED.FourLoop.MuonTau

noncomputable section

/-- Third-order Taylor remainder for the complex dilogarithm. -/
theorem complexDilog_remainder {w : ℂ} (hw : ‖w‖ < 1) :
    ‖complexDilog w - (w+w^2/4+w^3/9)‖ ≤ ‖w‖^4/(1-‖w‖) := by
  let f : ℕ → ℂ := fun n => w^(n+1)/((n:ℂ)+1)^2
  have hgeo := summable_geometric_of_lt_one (norm_nonneg w) hw
  have hf : Summable f := by
    apply Summable.of_norm_bounded (hgeo.mul_left ‖w‖)
    intro n
    unfold f
    rw [norm_div,norm_pow,norm_pow,← pow_succ' ]
    have e : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
      rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add,norm_real,Real.norm_of_nonneg (by positivity)]
    rw [e]
    exact div_le_self (by positivity) (by nlinarith)
  have he : (∑ i ∈ Finset.range 3, f i) = w+w^2/4+w^3/9 := by norm_num [f,Finset.sum_range_succ]
  have hsplit := hf.sum_add_tsum_nat_add 3
  rw [he] at hsplit
  have hsum : complexDilog w - (w+w^2/4+w^3/9) = ∑' n : ℕ, f (n+3) := by
    change (∑' n : ℕ, f n) - _ = _
    rw [← hsplit]
    ring
  rw [hsum]
  have hmajor : Summable (fun n : ℕ => ‖w‖^4*‖w‖^n) := hgeo.mul_left _
  have hineq : ∀ n : ℕ, ‖f (n+3)‖ ≤ ‖w‖^4*‖w‖^n := by
    intro n
    unfold f
    rw [norm_div,norm_pow,norm_pow]
    have e : ‖((n+3:ℕ):ℂ)+1‖ = (n:ℝ)+4 := by
      rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add,norm_real,Real.norm_of_nonneg (by positivity)]
      push_cast
      ring
    rw [e]
    calc _ ≤ ‖w‖^(n+3+1) := div_le_self (by positivity) (by nlinarith)
      _ = _ := by rw [show n+3+1=4+n by omega,pow_add]
  have h := tsum_of_norm_bounded hmajor.hasSum hineq
  rw [tsum_mul_left,tsum_geometric_of_lt_one (norm_nonneg w) hw, ← div_eq_mul_inv] at h
  exact h

/-- The four Taylor remainders used by the stable vertex formula. -/
def thetaA (w : ℂ) : ℂ := (log (1-w)+w+w^2/2+w^3/3)*(1-w)/w^4
def thetaB (w : ℂ) : ℂ := (log (1+w)-w+w^2/2-w^3/3)*(1-w)/w^4
def thetaP (w : ℂ) : ℂ := (complexDilog w-w-w^2/4-w^3/9)*(1-w)/w^4
def thetaQ (w : ℂ) : ℂ := (complexDilog (-w)+w-w^2/4+w^3/9)*(1-w)/w^4

private theorem scaledRemainder {w r : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0)
    (hr : ‖r‖ ≤ ‖w‖^4/(1-‖w‖)) :
    ‖r*(1-w)/w^4‖ ≤ ‖1-w‖/(1-‖w‖) := by
  rw [norm_div,norm_mul,norm_pow]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  calc _ ≤ (‖w‖^4/(1-‖w‖))*‖1-w‖/‖w‖^4 := by gcongr
    _ = _ := by field_simp

/-- The scaled logarithm and dilogarithm remainders have the same geometric bound. -/
theorem theta_bounds {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    ‖thetaA w‖ ≤ ‖1-w‖/(1-‖w‖) ∧ ‖thetaB w‖ ≤ ‖1-w‖/(1-‖w‖) ∧
    ‖thetaP w‖ ≤ ‖1-w‖/(1-‖w‖) ∧ ‖thetaQ w‖ ≤ ‖1-w‖/(1-‖w‖) := by
  have hA := Complex.norm_log_sub_logTaylor_le 3 (z := -w) (by simpa using hw)
  have hB := Complex.norm_log_sub_logTaylor_le 3 hw
  have hP := complexDilog_remainder hw
  have hQ := complexDilog_remainder (w := -w) (by simpa using hw)
  have h : ‖w‖^4*(1-‖w‖)⁻¹/4 ≤ ‖w‖^4/(1-‖w‖) := by
    rw [div_eq_mul_inv (‖w‖^4) (1-‖w‖)]
    exact div_le_self (by positivity) (by norm_num)
  refine ⟨scaledRemainder hw hw0 ?_,scaledRemainder hw hw0 ?_,scaledRemainder hw hw0 ?_,scaledRemainder hw hw0 ?_⟩
  · calc
      _ = ‖log (1 + -w) - logTaylor 4 (-w)‖ := by
        congr 1
        simp [Complex.logTaylor,Finset.sum_range_succ,sub_eq_add_neg]
        ring
      _ ≤ ‖w‖^4*(1-‖w‖)⁻¹/4 := by norm_num only [norm_neg,Nat.reduceAdd,Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num] at hA; exact hA
      _ ≤ _ := h
  · calc
      _ = ‖log (1 + w) - logTaylor 4 w‖ := by
        congr 1
        simp [Complex.logTaylor,Finset.sum_range_succ]
        ring
      _ ≤ ‖w‖^4*(1-‖w‖)⁻¹/4 := by norm_num only [Nat.reduceAdd,Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num] at hB; exact hB
      _ ≤ _ := h
  · convert hP using 1 <;> congr 1 <;> ring
  · rw [norm_neg] at hQ
    convert hQ using 1 <;> congr 1 <;> ring

/-- Stable complex continuation of the regularized vertex kernel. -/
def complexKernM (w : ℂ) : ℂ :=
    -(6*w^6 + 29*w^5 - 146*w^4 + 86*w^3 - 38*w^2 - 367*w + 142)/(54*(1+w)) +
    (6*w^8 - 31*w^7 + 28*w^6 - 117*w^4 + 291*w^3 + 84*w^2 - 92*w + 23)/
      (18*(1+w)^2)*(log w/(1-w)) +
    (1+w)*(3*w^4-5*w^3+7*w^2-5*w+3)/3*
      (log w*thetaA w+2*(log w*thetaB w)+2*thetaP w+4*thetaQ w) -
    (1-w)*(1+w)*(w^3+7*w^2-8*w+6)/6*thetaA w -
    (1-w)*(1+w)^2*(7*w^2-8*w+7)/6*thetaB w

/-- The complex kernel restricts to the frozen real formula. -/
theorem complexKernM_real {w : ℝ} (hw : w ∈ Ioo 0 1) : complexKernM (w:ℂ) = (kernM w:ℂ) := by
  have h0 : 0 < w := hw.1
  have hx : 0 < 1-w := by linarith [hw.2]
  have hp : 0 < 1+w := by positivity
  have eF : ∀ u : ℝ, ThreeLoop.fFour u =
      (23*u^6-37*u^5+124*u^4-86*u^3-57*u^2+99*u+78)/(72*(u-1)^2*u*(u+1)) +
      (12*u^8-11*u^7-78*u^6+21*u^5+4*u^4-15*u^3+13*u+6)/(12*(u-1)^3*u*(u+1)^2)*Real.log (-u) +
      (u+1)*(-u^3+7*u^2+8*u+6)/(12*u^2)*Real.log (1+u) +
      (-7*u^4-8*u^3+8*u+7)/(12*u^2)*Real.log (1-u) -
      (3*u^4+5*u^3+7*u^2+5*u+3)/(6*u^2)*
      (4*Li 2 u+2*Li 2 (-u)+Real.log (-u)*Real.log ((1-u)^2*(1+u))) := by
    intro u
    unfold ThreeLoop.fFour Li
    ring
  unfold complexKernM thetaA thetaB thetaP thetaQ
  rw [← ofReal_one,← ofReal_sub,← Complex.ofReal_log hx.le,← ofReal_add,← Complex.ofReal_log hp.le,
    ← Complex.ofReal_log h0.le,complexDilog_real,← ofReal_neg,complexDilog_real]
  push_cast
  unfold kernM ThreeLoop.kappaFour
  rw [show 1-w-1 = -w by ring,eF,neg_neg,show -w+1=1-w by ring,show 1- -w=1+w by ring,
    show 1+ -w=1-w by ring,Real.log_mul (by positivity) hx.ne',Real.log_pow]
  push_cast
  generalize (Real.log w:ℂ)=A
  generalize (Real.log (1-w):ℂ)=B
  generalize (Real.log (1+w):ℂ)=C
  generalize (Li 2 w:ℂ)=D
  generalize (Li 2 (-w):ℂ)=E
  have hW : (w:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hX : 1-(w:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hP : 1+(w:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hN : -(w:ℂ)-1 ≠ 0 := by
    intro h
    apply hP
    linear_combination -h
  field_simp
  ring

private theorem unit_slit {w : ℂ} (hw : ‖w‖ < 1) : (1+w) ∈ slitPlane ∧ (1-w) ∈ slitPlane := by
  have h := abs_re_le_norm w
  have hh := abs_le.mp h
  exact ⟨Or.inl (by simp only [add_re,one_re]; linarith [hh.1]),Or.inl (by simp only [sub_re,one_re]; linarith [hh.2])⟩

/-- The stable formula is holomorphic on the portion of the unit disc in the positive half-plane. -/
theorem complexKernM_diff {w : ℂ} (hw : ‖w‖ < 1) (hwre : 0 < w.re) :
    DifferentiableAt ℂ complexKernM w := by
  have hw0 : w ≠ 0 := by intro h; rw [h,zero_re] at hwre; linarith
  have h1 : 1+w ≠ 0 := by
    intro h
    have h' : ‖w‖ = 1 := by rw [show w = -1 by linear_combination h]; norm_num
    linarith
  have h2 : 1-w ≠ 0 := by
    intro h
    have h' : ‖w‖ = 1 := by rw [show w = 1 by linear_combination -h]; norm_num
    linarith
  have hlog : DifferentiableAt ℂ log w := differentiableAt_log (Or.inl hwre)
  have hlogp : DifferentiableAt ℂ (fun w => log (1+w)) w :=
    (differentiableAt_log (unit_slit hw).1).comp w (by fun_prop)
  have hlogm : DifferentiableAt ℂ (fun w => log (1-w)) w :=
    (differentiableAt_log (unit_slit hw).2).comp w (by fun_prop)
  have hd := complexDilog_diff hw
  have hdn : DifferentiableAt ℂ (fun w => complexDilog (-w)) w :=
    (complexDilog_diff (by simpa using hw : ‖-w‖ < 1)).comp w (by fun_prop)
  have hw4 : w^4 ≠ 0 := pow_ne_zero _ hw0
  have h54 : 54*(1+w) ≠ 0 := mul_ne_zero (by norm_num) h1
  have h18 : 18*(1+w)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h1)
  have hA : DifferentiableAt ℂ thetaA w := by unfold thetaA; fun_prop
  have hB : DifferentiableAt ℂ thetaB w := by unfold thetaB; fun_prop
  have hP : DifferentiableAt ℂ thetaP w := by unfold thetaP; fun_prop
  have hQ : DifferentiableAt ℂ thetaQ w := by unfold thetaQ; fun_prop
  unfold complexKernM
  fun_prop

/-- The logistic variables sum to one. -/
theorem complement_add_velocity {z : ℂ} (hz : innerStrip z) : 1-complementC z = velocityC z := by
  have hh : 1+exp z ≠ 0 := by
    intro h
    have h' := (logistic_den_bounds hz).1
    rw [h,norm_zero] at h'
    linarith
  unfold complementC velocityC
  field_simp
  ring

theorem complement_re_pos {z : ℂ} (hz : innerStrip z) : 0 < (complementC z).re := by
  have h := inner_exp_re_pos hz
  have hD : 0 < (1+exp z).re := by simp only [add_re,one_re]; linarith
  unfold complementC
  rw [inv_re]
  exact div_pos hD (normSq_pos.mpr (by intro h; rw [h,zero_re] at hD; linarith))

/-- On the outer strip the scaled theta remainders are bounded by four. -/
theorem complement_theta_ratio {z : ℂ} (hz : |z.im| ≤ 6/5) :
    ‖1-complementC z‖/(1-‖complementC z‖) ≤ 4 := by
  have hs : innerStrip z := by unfold innerStrip; linarith
  have hD := (logistic_den_bounds hs).1
  have hc := Real.one_sub_sq_div_two_le_cos (x := z.im)
  have hsq : z.im^2 ≤ (6/5:ℝ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hcos : 1/4 ≤ Real.cos z.im := by linarith
  have h : 1+Real.exp z.re/4 ≤ ‖1+exp z‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re,one_re,exp_re]
    linarith [mul_le_mul_of_nonneg_left hcos (Real.exp_pos z.re).le]
  rw [complement_add_velocity hs]
  unfold complementC velocityC
  rw [norm_inv,norm_div,norm_exp]
  -- Clear the positive real denominator directly.
  rw [div_le_iff₀ (by exact sub_pos.mpr ((inv_lt_one₀ (by linarith)).2 hD))]
  rw [div_le_iff₀ (by linarith : 0 < ‖1+exp z‖)]
  have he : 4*(1-‖1+exp z‖⁻¹)*‖1+exp z‖ = 4*(‖1+exp z‖-1) := by field_simp
  rw [he]
  linarith

private theorem complement_log_bound {z : ℂ} (hz : innerStrip z) :
    ‖log (complementC z)‖ ≤ |z.re|+6 := by
  unfold complementC
  have hs : (1+exp z) ∈ slitPlane := Or.inl (by simp only [add_re,one_re]; linarith [inner_exp_re_pos hz])
  rw [Complex.log_inv _ (slitPlane_arg_ne_pi hs),norm_neg]
  simpa [stripLog] using stripLog_norm hz (by norm_num : (1:ℝ) ∈ Icc 0 2)

private theorem complement_log_div_bound {z : ℂ} (hz : innerStrip z) :
    ‖log (complementC z)/(1-complementC z)‖ ≤ 2*(|z.re|+6) := by
  let v := velocityC z
  let w := complementC z
  have he : 1-w = v := complement_add_velocity hz
  have hv : v ≠ 0 := by
    unfold v velocityC
    exact div_ne_zero (exp_ne_zero _) (by
      intro h
      have h' := (logistic_den_bounds hz).1
      rw [h,norm_zero] at h'
      linarith)
  rw [norm_div, he]
  rcases le_or_gt ‖v‖ (1/2) with h|h
  · have hh := Complex.norm_log_one_add_half_le_self (z := -v) (by simpa using h)
    rw [show 1 + -v = w by rw [← he]; ring,norm_neg] at hh
    calc _ ≤ (3/2:ℝ) := (div_le_iff₀ (norm_pos_iff.mpr hv)).2 hh
      _ ≤ _ := by linarith [abs_nonneg z.re]
  · exact (div_le_div₀ (by positivity) (complement_log_bound hz) (by norm_num) h.le).trans (by ring_nf; rfl)

/-- A uniform polynomial bound for the stable vertex kernel on the outer strip. -/
theorem complexKernM_bound {z : ℂ} (hz : |z.im| ≤ 6/5) :
    ‖complexKernM (complementC z)‖ ≤ 3000*(1+|z.re|) := by
  let w := complementC z
  have hs : innerStrip z := by unfold innerStrip; linarith
  have hw := (complementC_bounds hs).1
  have hw0 : w ≠ 0 := by
    intro h
    have hre := complement_re_pos hs
    change 0 < w.re at hre
    rw [h,zero_re] at hre
    linarith
  have hwp : ‖1+w‖ ≤ 2 := by
    have h := norm_add_le (1:ℂ) w
    rw [norm_one] at h
    change ‖w‖ < 1 at hw
    linarith
  have hwm : ‖1-w‖ ≤ 2 := by
    have h := norm_sub_le (1:ℂ) w
    rw [norm_one] at h
    change ‖w‖ < 1 at hw
    linarith
  have hwpl : 1 ≤ ‖1+w‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re,one_re]
    linarith [complement_re_pos hs]
  have hpow (n : ℕ) : ‖w^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw.le
  have hmul (c : ℕ) (n : ℕ) : ‖(c:ℂ)*w^n‖ ≤ c := by
    rw [norm_mul,norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (hpow n)
  have hmul1 (c : ℕ) : ‖(c:ℂ)*w‖ ≤ c := by simpa using hmul c 1
  have hratio := complement_theta_ratio hz
  obtain ⟨hA,hB,hP,hQ⟩ := theta_bounds hw hw0
  have hA' : ‖thetaA w‖ ≤ 4 := hA.trans hratio
  have hB' : ‖thetaB w‖ ≤ 4 := hB.trans hratio
  have hP' : ‖thetaP w‖ ≤ 4 := hP.trans hratio
  have hQ' : ‖thetaQ w‖ ≤ 4 := hQ.trans hratio
  have hlog := complement_log_bound hs
  have hlogdiv := complement_log_div_bound hs
  let N0 : ℂ := 6*w^6 + 29*w^5 - 146*w^4 + 86*w^3 - 38*w^2 - 367*w + 142
  have hN0 : ‖N0‖ ≤ 814 := by
    unfold N0
    have h := (norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (hmul 6 6) (hmul 29 5)) (hmul 146 4)) (hmul 86 3)) (hmul 38 2)) (hmul1 367)) (show ‖(142:ℂ)‖ ≤ 142 by norm_num))
    norm_num at h
    exact h
  let N1 : ℂ := 6*w^8 - 31*w^7 + 28*w^6 - 117*w^4 + 291*w^3 + 84*w^2 - 92*w + 23
  have hN1 : ‖N1‖ ≤ 672 := by
    unfold N1
    have h := (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (hmul 6 8) (hmul 31 7)) (hmul 28 6)) (hmul 117 4)) (hmul 291 3)) (hmul 84 2)) (hmul1 92)) (show ‖(23:ℂ)‖ ≤ 23 by norm_num))
    norm_num at h
    exact h
  let N2 : ℂ := 3*w^4 - 5*w^3 + 7*w^2 - 5*w + 3
  have hN2 : ‖N2‖ ≤ 23 := by
    unfold N2
    have h := (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (hmul 3 4) (hmul 5 3)) (hmul 7 2)) (hmul1 5)) (show ‖(3:ℂ)‖ ≤ 3 by norm_num))
    norm_num at h
    exact h
  let N3 : ℂ := w^3 + 7*w^2 - 8*w + 6
  have hN3 : ‖N3‖ ≤ 22 := by
    unfold N3
    have h := (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (hpow 3) (hmul 7 2)) (hmul1 8)) (show ‖(6:ℂ)‖ ≤ 6 by norm_num))
    norm_num at h
    exact h
  let N4 : ℂ := 7*w^2 - 8*w + 7
  have hN4 : ‖N4‖ ≤ 22 := by
    unfold N4
    have h := (norm_add_le_of_le (norm_sub_le_of_le (hmul 7 2) (hmul1 8)) (show ‖(7:ℂ)‖ ≤ 7 by norm_num))
    norm_num at h
    exact h
  have h0 : ‖-N0/(54*(1+w))‖ ≤ 16 := by
    rw [norm_div,norm_neg,norm_mul,show ‖(54:ℂ)‖=54 by norm_num]
    calc
      _ ≤ (814:ℝ)/(54*1) := by gcongr
      _ ≤ _ := by norm_num
  have h1 : ‖N1/(18*(1+w)^2)*(log w/(1-w))‖ ≤ 76*(|z.re|+6) := by
    rw [norm_mul,norm_div,norm_mul,norm_pow,show ‖(18:ℂ)‖=18 by norm_num]
    have hden : 18 ≤ 18*‖1+w‖^2 := by nlinarith [sq_nonneg (‖1+w‖-1)]
    calc
      _ ≤ (672/18)*(2*(|z.re|+6)) := by
        exact mul_le_mul (div_le_div₀ (by norm_num) hN1 (by norm_num) hden) hlogdiv (norm_nonneg _) (by norm_num)
      _ ≤ _ := by nlinarith [abs_nonneg z.re]
  have h2a : ‖log w*thetaA w+2*(log w*thetaB w)+2*thetaP w+4*thetaQ w‖ ≤ 12*(|z.re|+6)+24 := by
    have h0 := norm_mul_le_of_le hlog hA'
    have h1 := norm_mul_le_of_le (show ‖(2:ℂ)‖ ≤ 2 by norm_num) (norm_mul_le_of_le hlog hB')
    have h2 := norm_mul_le_of_le (show ‖(2:ℂ)‖ ≤ 2 by norm_num) hP'
    have h3 := norm_mul_le_of_le (show ‖(4:ℂ)‖ ≤ 4 by norm_num) hQ'
    have hh := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le h0 h1) h2) h3
    linarith
  have h2 : ‖(1+w)*N2/3*(log w*thetaA w+2*(log w*thetaB w)+2*thetaP w+4*thetaQ w)‖ ≤
      16*(12*(|z.re|+6)+24) := by
    rw [norm_mul,norm_div,norm_mul,show ‖(3:ℂ)‖=3 by norm_num]
    have hN : ‖1+w‖*‖N2‖/3 ≤ 16 := by
      calc
        _ ≤ (2:ℝ)*23/3 := by gcongr
        _ ≤ _ := by norm_num
    exact mul_le_mul hN h2a (norm_nonneg _) (by norm_num)
  have h3 : ‖(1-w)*(1+w)*N3/6*thetaA w‖ ≤ 60 := by
    rw [norm_mul,norm_div,norm_mul,norm_mul,show ‖(6:ℂ)‖=6 by norm_num]
    calc
      _ ≤ (2:ℝ)*2*22/6*4 := by gcongr
      _ ≤ _ := by norm_num
  have h4 : ‖(1-w)*(1+w)^2*N4/6*thetaB w‖ ≤ 120 := by
    rw [norm_mul,norm_div,norm_mul,norm_mul,norm_pow,show ‖(6:ℂ)‖=6 by norm_num]
    calc
      _ ≤ (2:ℝ)*2^2*22/6*4 := by gcongr
      _ ≤ _ := by norm_num
  change ‖-N0/(54*(1+w)) + N1/(18*(1+w)^2)*(log w/(1-w)) +
      (1+w)*N2/3*(log w*thetaA w+2*(log w*thetaB w)+2*thetaP w+4*thetaQ w) -
      (1-w)*(1+w)*N3/6*thetaA w-(1-w)*(1+w)^2*N4/6*thetaB w‖ ≤ _
  have hh := norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le h0 h1) h2) h3) h4
  linarith [abs_nonneg z.re]

/-- The signed vertex continuation, with the electron chain removed. -/
def stripVertex (z : ℂ) : ℂ :=
  complementC z/(velocityC z)^2 * complexKernM (complementC z) -
    23/18 - 2*complementC z*stripInsertion spectralWeightTwo 1 z

/-- The continuation agrees with the kernel on the real photon curve. -/
theorem stripVertex_real (p : ℝ) :
    stripVertex (p:ℂ) = (vertexWeight (logistic p):ℂ) := by
  rw [stripVertex, complementC_real, velocityC_real, complexKernM_real, stripInsertion_two_real]
  · unfold kernM vertexWeight bubble
    rw [show 1-(1-logistic p) = logistic p by ring]
    push_cast
    have hx := logistic_mem p
    have h1 : (logistic p:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    have h2 : 1-(logistic p:ℂ) ≠ 0 := by exact_mod_cast (show 1-logistic p ≠ 0 by linarith [hx.2])
    field_simp
    ring
  · exact ⟨by linarith [(logistic_mem p).2], by linarith [(logistic_mem p).1]⟩

/-- The signed vertex lift is holomorphic in the outer strip. -/
theorem stripVertex_diff {z : ℂ} (hz : |z.im| < 6/5) : DifferentiableAt ℂ stripVertex z := by
  have hs : innerStrip z := by unfold innerStrip; linarith
  have hv := velocityC_diff hs
  have hw := complementC_diff hs
  have hK := (complexKernM_diff (complementC_bounds hs).1 (complement_re_pos hs)).comp z hw
  have hp := stripInsertion_differentiable spectralWeightTwo_integrable 1 hz
  have hv0 : velocityC z ≠ 0 := by
    unfold velocityC
    exact div_ne_zero (exp_ne_zero _) (by intro h; have hh := (logistic_den_bounds hs).1; rw [h,norm_zero] at hh; linarith)
  have hv2 := pow_ne_zero 2 hv0
  unfold stripVertex
  fun_prop

end
end QED.FourLoop.MuonTau
end
