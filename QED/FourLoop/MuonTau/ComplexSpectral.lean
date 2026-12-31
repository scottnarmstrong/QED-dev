module

public import QED.FourLoop.MuonTau.ComplexLogistic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Complex continuation and growth of the Källén–Sabry density -/

@[expose] public section

open Complex Real Set QED.Polylog
open scoped Real

namespace QED.FourLoop.MuonTau

noncomputable section

/-- The logarithms of `1+v`, `v`, and `1-v` in the spectral strip. -/
def rhoLogOne (z : ℂ) : ℂ := stripLog 2 z - stripLog 1 z

def rhoLogV (z : ℂ) : ℂ := z - stripLog 1 z

def rhoLogW (z : ℂ) : ℂ := -stripLog 1 z

/-- The density with the three logarithms decomposed into their single-valued strip forms. -/
def complexRho (z : ℂ) : ℂ :=
  let v := velocityC z
  let F := 1/2 + v^2/3 - v^4/6
  let A := 11/16 + 11/24*v^2 - 7/48*v^4
  let B := 5/8 - 3/8*v^2
  let C := 1/2 - v^2/6
  let L1 := rhoLogOne z
  let L2 := rhoLogV z
  let L3 := rhoLogW z
  let r := spectralRatioC z
  (A+F*(3*L1-3*(Real.log 2 : ℂ)-2*L2))*(L1-L3) +
    v*(B-C*(6*(Real.log 2 : ℂ)+4*L2-3*(L1+L3))) +
    2*F*(2*complexDilog r+complexDilog (-r))

/-- The spectral density is holomorphic throughout the inner strip. -/
theorem complexRho_diff {z : ℂ} (hz : innerStrip z) : DifferentiableAt ℂ complexRho z := by
  have hv := velocityC_diff hz
  have h1 : DifferentiableAt ℂ rhoLogOne z :=
    (stripLog_diff hz (by norm_num : (0:ℝ) ≤ 2)).sub (stripLog_diff hz (by norm_num : (0:ℝ) ≤ 1))
  have h2 : DifferentiableAt ℂ rhoLogV z := differentiableAt_id.sub (stripLog_diff hz (by norm_num : (0:ℝ) ≤ 1))
  have h3 : DifferentiableAt ℂ rhoLogW z := (stripLog_diff hz (by norm_num : (0:ℝ) ≤ 1)).neg
  have hr := spectralRatioC_diff hz
  have hd : DifferentiableAt ℂ (fun w => complexDilog (spectralRatioC w)) z :=
    (complexDilog_diff (spectralRatioC_norm hz)).comp z hr
  have hd' : DifferentiableAt ℂ (fun w => complexDilog (-spectralRatioC w)) z :=
    (complexDilog_diff (by rw [norm_neg]; exact spectralRatioC_norm hz)).comp z hr.neg
  unfold complexRho
  dsimp only
  fun_prop

private theorem rhoLogOne_bound {z : ℂ} (hz : innerStrip z) : ‖rhoLogOne z‖ ≤ 2*|z.re|+12 := by
  unfold rhoLogOne
  have h := (norm_sub_le _ _).trans (add_le_add (stripLog_norm hz (by norm_num : (2:ℝ) ∈ Icc 0 2))
     (stripLog_norm hz (by norm_num : (1:ℝ) ∈ Icc 0 2)))
  linarith

private theorem rhoLogV_bound {z : ℂ} (hz : innerStrip z) : ‖rhoLogV z‖ ≤ 2*|z.re|+8 := by
  unfold rhoLogV
  have h := (norm_sub_le z (stripLog 1 z)).trans (add_le_add (norm_le_abs_re_add_abs_im z) (stripLog_norm hz (by norm_num : (1:ℝ) ∈ Icc 0 2)))
  unfold innerStrip at hz
  linarith

private theorem rhoLogW_bound {z : ℂ} (hz : innerStrip z) : ‖rhoLogW z‖ ≤ |z.re|+6 := by
  unfold rhoLogW
  rw [norm_neg]
  exact stripLog_norm hz (by norm_num)

private theorem monomial_bound {v : ℂ} (hv : ‖v‖ ≤ 1) (c : ℝ) (n : ℕ) :
    ‖(c:ℂ)*v^n‖ ≤ |c| := by
  rw [norm_mul,norm_real,Real.norm_eq_abs,norm_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)

/-- The strip density is bounded by a quadratic in the real part of its parameter. -/
theorem complexRho_bound {z : ℂ} (hz : innerStrip z) : ‖complexRho z‖ ≤ 2000*(1+|z.re|)^2 := by
  let v := velocityC z
  have hv : ‖v‖ ≤ 1 := (velocityC_bounds hz).1.le
  let F : ℂ := 1/2+v^2/3-v^4/6
  let A : ℂ := 11/16+11/24*v^2-7/48*v^4
  let B : ℂ := 5/8-3/8*v^2
  let C : ℂ := 1/2-v^2/6
  have hF : ‖F‖ ≤ 1 := by
    unfold F
    have h := norm_sub_le_of_le (norm_add_le_of_le (show ‖(1/2:ℂ)‖ ≤ 1/2 by norm_num)
      (show ‖v^2/3‖ ≤ 1/3 by rw [norm_div,norm_pow,show ‖(3:ℂ)‖=3 by norm_num]; exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hv) (by norm_num)))
      (show ‖v^4/6‖ ≤ 1/6 by rw [norm_div,norm_pow,show ‖(6:ℂ)‖=6 by norm_num]; exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hv) (by norm_num))
    norm_num at h
    exact h
  have hA : ‖A‖ ≤ 2 := by
    unfold A
    have h := norm_sub_le_of_le (norm_add_le_of_le (show ‖(11/16:ℂ)‖ ≤ 11/16 by norm_num)
      (show ‖(11/24:ℂ)*v^2‖ ≤ 11/24 by rw [norm_mul,norm_pow,show ‖(11/24:ℂ)‖=(11/24:ℝ) by norm_num]; exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg _) hv)))
      (show ‖(7/48:ℂ)*v^4‖ ≤ 7/48 by rw [norm_mul,norm_pow,show ‖(7/48:ℂ)‖=(7/48:ℝ) by norm_num]; exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg _) hv))
    linarith
  have hB : ‖B‖ ≤ 1 := by
    unfold B
    have h := norm_sub_le_of_le (show ‖(5/8:ℂ)‖ ≤ 5/8 by norm_num)
      (show ‖(3/8:ℂ)*v^2‖ ≤ 3/8 by rw [norm_mul,norm_pow,show ‖(3/8:ℂ)‖=(3/8:ℝ) by norm_num]; exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg _) hv))
    linarith
  have hC : ‖C‖ ≤ 1 := by
    unfold C
    have h := norm_sub_le_of_le (show ‖(1/2:ℂ)‖ ≤ 1/2 by norm_num)
      (show ‖v^2/6‖ ≤ 1/6 by rw [norm_div,norm_pow,show ‖(6:ℂ)‖=6 by norm_num]; exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hv) (by norm_num))
    linarith
  have hL1 := rhoLogOne_bound hz
  have hL2 := rhoLogV_bound hz
  have hL3 := rhoLogW_bound hz
  have hlog : ‖(Real.log 2:ℂ)‖ ≤ 1 := by rw [norm_real,Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hD := complexDilog_norm_le (spectralRatioC_norm hz).le
  have hD' := complexDilog_norm_le (show ‖-spectralRatioC z‖ ≤ 1 by rw [norm_neg]; exact (spectralRatioC_norm hz).le)
  have hE1 : ‖3*rhoLogOne z-3*(Real.log 2:ℂ)-2*rhoLogV z‖ ≤ 55+10*|z.re| := by
    have ha := norm_sub_le_of_le (norm_sub_le_of_le (show ‖3*rhoLogOne z‖ ≤ 3*(2*|z.re|+12) by rw [norm_mul]; norm_num; gcongr)
      (show ‖3*(Real.log 2:ℂ)‖ ≤ 3 by rw [norm_mul,show ‖(3:ℂ)‖=3 by norm_num]; linarith))
      (show ‖2*rhoLogV z‖ ≤ 2*(2*|z.re|+8) by rw [norm_mul]; norm_num; gcongr)
    linarith
  have hE2 : ‖6*(Real.log 2:ℂ)+4*rhoLogV z-3*(rhoLogOne z+rhoLogW z)‖ ≤ 92+17*|z.re| := by
    have hsum : ‖rhoLogOne z+rhoLogW z‖ ≤ 3*|z.re|+18 := by
      have := norm_add_le_of_le hL1 hL3
      linarith
    have ha := norm_sub_le_of_le (norm_add_le_of_le (show ‖6*(Real.log 2:ℂ)‖ ≤ 6 by rw [norm_mul,show ‖(6:ℂ)‖=6 by norm_num]; linarith)
      (show ‖4*rhoLogV z‖ ≤ 4*(2*|z.re|+8) by rw [norm_mul]; norm_num; gcongr))
      (show ‖3*(rhoLogOne z+rhoLogW z)‖ ≤ 3*(3*|z.re|+18) by rw [norm_mul]; norm_num; gcongr)
    linarith
  have hE3 : ‖rhoLogOne z-rhoLogW z‖ ≤ 18+3*|z.re| := by
    have := norm_sub_le_of_le hL1 hL3
    linarith
  have hpart1 : ‖(A+F*(3*rhoLogOne z-3*(Real.log 2:ℂ)-2*rhoLogV z))*(rhoLogOne z-rhoLogW z)‖ ≤
      (57+10*|z.re|)*(18+3*|z.re|) := by
    have hm := norm_mul_le_of_le hF hE1
    have hs := norm_add_le_of_le hA hm
    rw [norm_mul]
    apply mul_le_mul _ hE3 (norm_nonneg _) (by positivity)
    linarith
  have hpart2 : ‖v*(B-C*(6*(Real.log 2:ℂ)+4*rhoLogV z-3*(rhoLogOne z+rhoLogW z)))‖ ≤ 93+17*|z.re| := by
    have hm := norm_mul_le_of_le hC hE2
    have hs := norm_sub_le_of_le hB hm
    rw [norm_mul]
    refine (mul_le_mul hv hs (norm_nonneg _) (by norm_num)).trans ?_
    linarith
  have hpart3 : ‖2*F*(2*complexDilog (spectralRatioC z)+complexDilog (-spectralRatioC z))‖ ≤ 12 := by
    have hs := norm_add_le_of_le (norm_mul_le_of_le (show ‖(2:ℂ)‖ ≤ 2 by norm_num) hD) hD'
    have hm := norm_mul_le_of_le (norm_mul_le_of_le (show ‖(2:ℂ)‖ ≤ 2 by norm_num) hF) hs
    linarith
  unfold complexRho
  change ‖(A+F*(3*rhoLogOne z-3*(Real.log 2:ℂ)-2*rhoLogV z))*(rhoLogOne z-rhoLogW z) +
    v*(B-C*(6*(Real.log 2:ℂ)+4*rhoLogV z-3*(rhoLogOne z+rhoLogW z)))+
     2*F*(2*complexDilog (spectralRatioC z)+complexDilog (-spectralRatioC z))‖ ≤ _
  have h := norm_add_le_of_le (norm_add_le_of_le hpart1 hpart2) hpart3
  refine h.trans ?_
  nlinarith [abs_nonneg z.re,sq_nonneg |z.re|]

private theorem rhoLogOne_real (p : ℝ) : rhoLogOne (p:ℂ) = (Real.log (1+logistic p):ℂ) := by
  unfold rhoLogOne
  rw [stripLog_real 2 p (by norm_num), stripLog_real 1 p (by norm_num), ← Complex.ofReal_sub]
  congr 1
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  unfold logistic
  field_simp
  ring

private theorem rhoLogV_real (p : ℝ) : rhoLogV (p:ℂ) = (Real.log (logistic p):ℂ) := by
  unfold rhoLogV
  rw [stripLog_real 1 p (by norm_num), ← Complex.ofReal_sub]
  congr 1
  unfold logistic
  rw [Real.log_div (Real.exp_pos p).ne' (by positivity), Real.log_exp, one_mul]

private theorem rhoLogW_real (p : ℝ) : rhoLogW (p:ℂ) = (Real.log (1-logistic p):ℂ) := by
  unfold rhoLogW
  rw [stripLog_real 1 p (by norm_num), ← Complex.ofReal_neg]
  congr 1
  rw [logistic_one_sub, one_div, Real.log_inv, one_mul]

private theorem spectralRatioC_real (p : ℝ) : spectralRatioC (p:ℂ) = (((1-logistic p)/(1+logistic p):ℝ):ℂ) := by
  unfold spectralRatioC
  rw [logistic_one_sub]
  unfold logistic
  have he : (1 + 2 * Real.exp p)⁻¹ = 1 / (1+Real.exp p) / (1+Real.exp p/(1+Real.exp p)) := by
    field_simp
    ring
  rw [← he]
  push_cast
  rfl

/-- On the real line the analytic density is exactly the frozen spectral function. -/
theorem complexRho_real (p : ℝ) : complexRho (p:ℂ) = (ThreeLoop.ksRhoFour (logistic p):ℂ) := by
  let v := logistic p
  have hv := logistic_mem p
  have hv0 : 0 < v := hv.1
  have hv1 : v < 1 := hv.2
  have hw : 0 < 1-v := by linarith
  have he : 0 < 1-v^2 := by nlinarith
  have h1 : Real.log ((1+v)^3/(8*v^2)) = 3*Real.log (1+v)-3*Real.log 2-2*Real.log v := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rw [show (8:ℝ)=2^3 by norm_num, Real.log_pow]
    push_cast
    ring
  have h2 : Real.log ((1+v)/(1-v)) = Real.log (1+v)-Real.log (1-v) :=
    Real.log_div (by positivity) hw.ne'
  have h3 : Real.log (64*v^4/(1-v^2)^3) = 6*Real.log 2+4*Real.log v-3*(Real.log (1+v)+Real.log (1-v)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow, show (64:ℝ)=2^6 by norm_num, Real.log_pow,
      show 1-v^2=(1+v)*(1-v) by ring, Real.log_mul (by positivity) hw.ne']
    push_cast
    ring
  unfold complexRho
  dsimp only
  rw [velocityC_real,rhoLogOne_real,rhoLogV_real,rhoLogW_real,spectralRatioC_real,← Complex.ofReal_neg,
    complexDilog_real,complexDilog_real]
  change _ = (ThreeLoop.ksRhoFour v : ℂ)
  unfold ThreeLoop.ksRhoFour
  rw [h1,h2,h3]
  have hLi : (∑' n : ℕ, ((1-v)/(1+v))^(n+1)/((n:ℝ)+1)^2) = Li 2 ((1-v)/(1+v)) := rfl
  have hLi' : (∑' n : ℕ, (-((1-v)/(1+v)))^(n+1)/((n:ℝ)+1)^2) = Li 2 (-((1-v)/(1+v))) := rfl
  rw [hLi,hLi']
  push_cast
  rfl

end
end QED.FourLoop.MuonTau
end
