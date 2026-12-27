/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgePhoton
public import QED.FourLoop.SetOneC.NumKernel
public import QED.FourLoop.SetOneC.NumConst

/-!
# The Euclidean kernel in terms of the inner functions

The integrand `energyDens` is `Num.kernelIntegrand`, and `bubble` is `Num.loopJ`. So the kernel
`T(K, L)` has the closed form `Num.RelMain.kernelT` plus elementary terms.

The factor `C(L)` of the mass counterterm (`massFactor`) is not equal to `3 / (L + 4)`, which stands
in its place in `Num.RelMain.bracket`: at `L = 2` the values are `1` and `1 / 2`. The two integrands
over `L` therefore differ by `massRest`, which is `piHatTwo L * (C(L) - 3 / (L + 4))` times a
function of `K`. Its integral over `L > 0` is explicit (`integral_massRest`), and
`integral_kernel_bracket` is the resulting relation between the two integrals over `L`.

`dressedPol_eq_integral` is the integral formula for the dressed polarization with
`Num.kernelIntegrand` written out, and `dressedPol_eq_bracket` the one with the bracket. Both have
the integrability of the bracket over `L` as a hypothesis. It is proved for every `0 < K` by
`integrableOn_bracket_of_decay` (BridgeBracket.lean) with `kernel_decay` (BridgeDecay.lean).
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

variable {K L s : ℝ}

/-! ### The integrand over the squared energy -/

theorem velocity_eq (hs : 4 < s) : velocity s = Num.rootW s / s := by
  have h0 : 0 < s := by linarith
  rw [velocity, Num.rootW, eq_div_iff h0.ne']
  nth_rewrite 2 [← sqrt_sq h0.le]
  rw [← sqrt_mul' _ (sq_nonneg s)]
  congr 1
  field_simp

/-- The two forms of the integrand over the squared energy agree. -/
theorem energyDens_eq (K L : ℝ) (hs : 4 < s) :
    energyDens K L s = Num.kernelIntegrand K L s := by
  have hn : energySum K L s = Num.sumN K L s := rfl
  have hr : energyRoot K L s = Num.rootR K L s := rfl
  have hl : energyLog K L s = Num.logL K L s := by
    rw [energyLog, velocity_eq hs, hn, hr, Num.logL]
  rw [energyDens, energyPoly, energyG, hl, velocity_eq hs, hn, hr, Num.kernelIntegrand, Num.denQ]
  simp only [one_div]
  ring

/-! ### The bubble -/

/-- The bubble integral is the one-loop function. -/
theorem bubble_eq (hK : 0 < K) : bubble K = Num.loopJ K := by
  have h4 : 0 < 4 / K := by positivity
  have hY1 : 1 < √(1 + 4 / K) := by rw [lt_sqrt (by norm_num)]; linarith
  have hY2 : √(1 + 4 / K) ^ 2 = 1 + 4 / K := sq_sqrt (by linarith)
  rw [bubble, Num.loopJ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  generalize √(1 + 4 / K) = Y at *
  have hY0 : Y ≠ 0 := by linarith
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun x => 1 / (K * Y) * log ((Y + (2 * x - 1)) / (Y - (2 * x - 1))))
      (1 + x * (1 - x) * K)⁻¹ x := fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx
    have hb : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
    refine ((Num.Flow.hasDerivAt_logRatio (hasDerivAt_const x Y) hb (by linarith [hx.1])
      (by linarith [hx.2])).const_mul _).congr_deriv ?_
    have h1 : 0 < 1 + x * (1 - x) * K := by
      have := mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) hK.le
      linarith
    have h2 : (Y + (2 * x - 1)) * (Y - (2 * x - 1)) = 4 / K * (1 + x * (1 - x) * K) := by
      rw [show (Y + (2 * x - 1)) * (Y - (2 * x - 1)) = Y ^ 2 - (2 * x - 1) ^ 2 by ring, hY2]
      field_simp
      ring
    rw [h2]
    field_simp
    ring
  have hc : ContinuousOn (fun x : ℝ => (1 + x * (1 - x) * K)⁻¹) (uIcc 0 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have := mul_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2)) hK.le
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have e1 : (Y + (2 * 0 - 1)) / (Y - (2 * 0 - 1)) = ((Y + 1) / (Y - 1))⁻¹ := by
    rw [inv_div]; congr 1 <;> ring
  have e2 : (Y + (2 * 1 - 1)) / (Y - (2 * 1 - 1)) = (Y + 1) / (Y - 1) := by norm_num
  rw [e1, e2, log_inv]
  ring

/-! ### The kernel -/

/-- The factor of the mass counterterm is the function `Num.Const.shellC`. -/
theorem massFactor_eq (L : ℝ) : massFactor L = Num.Const.shellC L := rfl

/-- **The closed form of the kernel** `T(K, L)`. -/
theorem bridgeKernel_eq (hK : 0 < K) (hL : 0 < L) :
    bridgeKernel K L = Num.RelMain.kernelT K L - 64 + 48 * Num.loopJ K + 48 * Num.loopJ L -
      48 * massFactor L * (Num.loopJ K - 1) := by
  rw [bridgeKernel, setIntegral_congr_fun measurableSet_Ioi fun s hs => energyDens_eq K L hs,
    (Num.integral_kernel hK hL).2, bubble_eq hK, bubble_eq hL]

/-- The difference of the two integrands over `L`, caused by `C(L) - 3 / (L + 4)`. -/
def massRest (K L : ℝ) : ℝ :=
  -(48 * (Num.loopJ K - 1) / K + 8) * (ThreeLoop.piHatTwo L * (massFactor L - 3 / (L + 4)))

/-- **The integrand over `L`**, pointwise: the bracket of the numerical part, which has
`3 / (L + 4)` in place of `C(L)`, plus the explicit rest. -/
theorem kernel_bracket (hK : 0 < K) (hL : 0 < L) :
    ThreeLoop.piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L) =
      Num.RelMain.bracket K L + massRest K L := by
  rw [bridgeKernel_eq hK hL, kernelZero, bubble_eq hL, Num.RelMain.bracket, massRest,
    Num.Const.piHatTwo_eq hL]
  ring

/-- The integral of the rest over `L`. -/
theorem integral_massRest (K : ℝ) :
    IntegrableOn (massRest K) (Ioi 0) ∧ ∫ L in Ioi (0 : ℝ), massRest K L =
      -(48 * (Num.loopJ K - 1) / K + 8) * (2 / 3 * (π ^ 2 - 25 / 8 - 8 * log 2)) := by
  obtain ⟨h1, h2⟩ := Num.Const.integral_piHatTwo_shell
  refine ⟨h1.const_mul _, ?_⟩
  rw [← h2]
  exact integral_const_mul _ _

/-- **The integral over `L`**: if the bracket is integrable, then so is the integrand with `C(L)`,
and with the factor `-1 / 48` the two integrals differ by the constant `π² - 25 / 8 - 8 log 2` times
`2 / 3 * (J(K) - 1) / K + 1 / 9`. -/
theorem integral_kernel_bracket (hK : 0 < K)
    (hB : IntegrableOn (Num.RelMain.bracket K) (Ioi 0)) :
    IntegrableOn (fun L => ThreeLoop.piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L))
        (Ioi 0) ∧
      -(1 / 48) * ∫ L in Ioi (0 : ℝ),
          ThreeLoop.piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L) =
        -(1 / 48) * (∫ L in Ioi (0 : ℝ), Num.RelMain.bracket K L) +
          (π ^ 2 - 25 / 8 - 8 * log 2) * (2 / 3 * (Num.loopJ K - 1) / K + 1 / 9) := by
  obtain ⟨h1, h2⟩ := integral_massRest K
  have he : EqOn (fun L => Num.RelMain.bracket K L + massRest K L)
      (fun L => ThreeLoop.piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L)) (Ioi 0) :=
    fun L hL => (kernel_bracket hK hL).symm
  refine ⟨(hB.add h1).congr_fun he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_add hB h1, h2]
  ring

/-- The integrand with `C(L)` is integrable if and only if the bracket is. -/
theorem integrableOn_kernel_iff (hK : 0 < K) :
    IntegrableOn (fun L => ThreeLoop.piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L))
        (Ioi 0) ↔ IntegrableOn (Num.RelMain.bracket K) (Ioi 0) := by
  refine ⟨fun h => (h.sub (integral_massRest K).1).congr_fun (fun L hL => ?_) measurableSet_Ioi,
    fun h => (integral_kernel_bracket hK h).1⟩
  simp only [Pi.sub_apply]
  rw [kernel_bracket hK hL, add_sub_cancel_right]

/-! ### The dressed polarization -/

/-- **The dressed polarization as an integral over `L`**, with the kernel integral over `s`
written out. -/
theorem dressedPol_eq_integral (hK : 0 < K)
    (hB : IntegrableOn (Num.RelMain.bracket K) (Ioi 0)) :
    IntegrableOn (fun L => ThreeLoop.piHatTwo L *
        (((∫ s in Ioi (4 : ℝ), Num.kernelIntegrand K L s) - 64 + 48 * Num.loopJ K +
            48 * Num.loopJ L - 48 * Num.Const.shellC L * (Num.loopJ K - 1) - 16) / K -
          ((-12 * (L ^ 2 + 4 * L + 12) + 72 * (L + 2) * Num.loopJ L) / (L * (L + 4) ^ 2) +
            8 * Num.Const.shellC L))) (Ioi 0) ∧
      dressedPol K = -(1 / 48) * ∫ L in Ioi (0 : ℝ), ThreeLoop.piHatTwo L *
        (((∫ s in Ioi (4 : ℝ), Num.kernelIntegrand K L s) - 64 + 48 * Num.loopJ K +
            48 * Num.loopJ L - 48 * Num.Const.shellC L * (Num.loopJ K - 1) - 16) / K -
          ((-12 * (L ^ 2 + 4 * L + 12) + 72 * (L + 2) * Num.loopJ L) / (L * (L + 4) ^ 2) +
            8 * Num.Const.shellC L)) := by
  have hi := (integrableOn_kernel_iff hK).2 hB
  have he : EqOn (fun L => ThreeLoop.piHatTwo L * ((bridgeKernel K L - 16) / K - kernelZero L))
      (fun L => ThreeLoop.piHatTwo L *
        (((∫ s in Ioi (4 : ℝ), Num.kernelIntegrand K L s) - 64 + 48 * Num.loopJ K +
            48 * Num.loopJ L - 48 * Num.Const.shellC L * (Num.loopJ K - 1) - 16) / K -
          ((-12 * (L ^ 2 + 4 * L + 12) + 72 * (L + 2) * Num.loopJ L) / (L * (L + 4) ^ 2) +
            8 * Num.Const.shellC L))) (Ioi 0) := fun L hL => by
    simp only
    rw [bridgeKernel_eq hK hL, (Num.integral_kernel hK hL).2, kernelZero, bubble_eq hL,
      massFactor_eq]
  exact ⟨hi.congr_fun he measurableSet_Ioi, (dressedPol_eq_kernel hK hi).trans
    (congrArg _ (setIntegral_congr_fun measurableSet_Ioi he))⟩

/-- **The dressed polarization in terms of the bracket.** -/
theorem dressedPol_eq_bracket (hK : 0 < K)
    (hB : IntegrableOn (Num.RelMain.bracket K) (Ioi 0)) :
    dressedPol K = -(1 / 48) * (∫ L in Ioi (0 : ℝ), Num.RelMain.bracket K L) +
      (π ^ 2 - 25 / 8 - 8 * log 2) * (2 / 3 * (Num.loopJ K - 1) / K + 1 / 9) := by
  obtain ⟨h1, h2⟩ := integral_kernel_bracket hK hB
  exact (dressedPol_eq_kernel hK h1).trans h2

/-- The density in the squared photon momentum, weighted with the one-loop polarization. -/
theorem eucDensity_bracket (hK : 0 < K) (hL : 0 < L) :
    ThreeLoop.piHatTwo L * eucDensity K L / L =
      -(1 / 48) * (Num.RelMain.bracket K L + massRest K L) := by
  rw [← kernel_bracket hK hL, eucDensity_eq hK hL]
  field_simp

end

end QED.FourLoop.DressedLoop.Bridge

end
