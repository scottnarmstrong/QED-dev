/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumMainZero
public import QED.FourLoop.SetOneC.NumExpand
public import QED.FourLoop.SetOneC.BridgeBracket
public import QED.FourLoop.SetOneC.BridgeDecay
public import QED.FourLoop.SetOneC.NumOuterSystem
public import QED.FourLoop.SetOneC.NumFlow
public import QED.FourLoop.SetOneC.NumSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group I(c), decimals: the dressed polarization in terms of the outer functions

The dressed polarization is an explicit function of `K` minus `1 / 48` times the integral over
`L > 0` of `RelMain.bracket K`. The main relation writes this integrand as a combination of the
integrands of the outer functions plus the derivative of a primitive with equal limits at both
ends, so the dressed polarization is the combination `polRow` of the outer functions plus
`π ^ 2 * polPi`: this is `polarizationStatement`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set QED.Polylog

namespace QED.FourLoop.DressedLoop.Num
namespace Main
open RelMain Outer
open _root_.QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K : ℝ}

/-- A function of order `log L / L ^ (n + 1)` is small after multiplication by `L ^ n`. -/
theorem small_of_isBigO {f : ℝ → ℝ} (n : ℕ)
    (h : f =O[atTop] fun L => log L / L ^ (n + 1)) : Small fun L => f L * L ^ n := fun k => by
  have h₁ := (h.mul (Asymptotics.isBigO_refl (fun L : ℝ => L ^ n) atTop)).mul
    (Asymptotics.isBigO_refl (fun L : ℝ => log L ^ k) atTop)
  refine h₁.trans_tendsto ((small_inv (k + 1)).congr' ?_)
  filter_upwards [log_large] with L hL
  have h₂ := hL.1.ne'
  field_simp
  ring

/-- **The expansions hold for every `K > 0`.** -/
theorem farTable {K : ℝ} (hK : 0 < K) : FarTable K where
  E := small_of_isBigO 3 (Expand.funE_expand hK)
  J := (small_of_isBigO 3 Expand.loopJ_expand).congr fun L _ => by ring
  Q := (small_of_isBigO 4 (Expand.funQ_expand hK)).congr fun L _ => by ring
  N := small_of_isBigO 2 (Expand.funN_expand hK)
  A := small_of_isBigO 2 (Expand.funA_expand hK)
  F := (small_of_isBigO 1 (Expand.funF_expand hK)).congr fun L _ => by ring

/-- **The integral of the combination** of the integrands in the main relation. -/
theorem has_comb (hK : 0 < K) : Has (comb K)
    (c1 K * outF K + c2 K * outQ0 K + c3 K * (loopJ K * (2 * log 2)) + c4 K * outSg K +
      c5 K * outV0 K + c6 K * outV1 K + c7 K * (7 * zeta3) + c8 K * (1 / 4) + c9 K * outE K +
      c10 K * outN2 K + c11 K * outN1 K + c12 K * outXx K + c13 K * (loopJ K * (1 / 4)) +
      c14 K * 0 + c15 K * outB0 K + c16 K * (2 * log 2) + c17 K * outNl K + c18 K * outQl K +
      c19 K * outU0 K + c20 K * outU1 K) := by
  have hKJ : Has (intKJ K) (loopJ K * (2 * log 2)) := by
    have h := (has_J (K := K)).mul_left (loopJ K)
    have e : intKJ K = fun L => loopJ K * intJ K L := funext fun L => mul_div_assoc _ _ _
    rwa [e]
  have hJJ : Has (intJJ K) (7 * zeta3) := Const.integral_loopJ_sq
  exact ((((((((((((((((((((has_F hK).mul_left _).add ((has_Q0 hK).mul_left _)).add
    (hKJ.mul_left _)).add ((has_S hK).mul_left _)).add ((has_V0 hK).mul_left _)).add
    ((has_V1 hK).mul_left _)).add (hJJ.mul_left _)).add (has_One.mul_left _)).add
    ((has_E hK).mul_left _)).add ((has_N2 hK).mul_left _)).add ((has_N1 hK).mul_left _)).add
    ((has_X hK).mul_left _)).add (has_K.mul_left _)).add
    ((has_Zero hK fun _ _ hx hL hne => innerDerivs hx hL hne).mul_left _)).add
    ((has_B0 hK).mul_left _)).add (has_J.mul_left _)).add ((has_NL hK).mul_left _)).add
    ((has_QL hK).mul_left _)).add ((has_U0 hK).mul_left _)).add ((has_U1 hK).mul_left _)

theorem continuousOn_cert (hK : 0 < K) : ContinuousOn (cert K) (Ioi 0) := by
  have hE := slice continuousOn_funE hK.le
  have hF := slice continuousOn_funF hK.le
  have hN := slice continuousOn_funN hK.le
  have hQ := slice continuousOn_funQ hK.le
  have hA := slice continuousOn_funA hK.le
  have hJ := continuousOn_loopJ
  have c {f f' : ℝ → ℝ} (h : ∀ L, 0 < L → HasDerivAt f (f' L) L) : ContinuousOn f (Ioi 0) :=
    fun L hL => (h L hL).continuousAt.continuousWithinAt
  have b₁ := c fun L hL => hasDerivAt_bE0 K hL
  have b₂ := c fun L hL => hasDerivAt_bE1 K hL
  have b₃ := c fun L hL => hasDerivAt_bF0 K hL
  have b₄ := c fun L hL => hasDerivAt_bF1 K hL
  have b₅ := c fun L hL => hasDerivAt_bN0 K hL
  have b₆ := c fun L hL => hasDerivAt_bN1 K hL
  have b₇ := c fun L hL => hasDerivAt_bQ0 K hL
  have b₈ := c fun L hL => hasDerivAt_bQ1 K hL
  have b₉ := c fun L hL => hasDerivAt_bA0 K hL
  have d₁ := c fun L hL => hasDerivAt_bA1 K hL
  have d₂ := c fun L hL => hasDerivAt_bOne0 K hL
  have d₃ := c fun L hL => hasDerivAt_bOne1 K hL
  have d₄ := c fun L hL => hasDerivAt_bOne2 K hL
  have d₅ := c fun L hL => hasDerivAt_bJK0 K hL
  have d₆ := c fun L hL => hasDerivAt_bJK1 K hL
  unfold cert
  fun_prop

/-- **The boundary terms cancel**: the integral of the bracket is the integral of the
combination. -/
theorem integral_bracket (hK : 0 < K) (hi : IntegrableOn (bracket K) (Ioi 0)) :
    ∫ L in Ioi (0 : ℝ), bracket K L = ∫ L in Ioi (0 : ℝ), comb K L := by
  have hc := (has_comb hK).1
  have h := QED.Quadrature.Boundary.integral_deriv_off_point (p := K)
    (b := fun L => bracket K L - comb K L) (continuousOn_cert hK)
    (fun L hL hne => by
      obtain ⟨h₁, h₂⟩ := rel hK hL (sub_ne_zero.2 hne.symm) (innerDerivs hK hL hne.symm)
      exact h₁.hasDerivAt.congr_deriv (by linear_combination -h₂))
    (hi.sub hc) (tendsto_cert_zero hK) (tendsto_cert_far hK (farTable hK))
  rw [integral_sub hi hc, sub_self] at h
  exact sub_eq_zero.1 h

/-- **The dressed polarization in terms of the outer functions**, for one value of `K`. -/
theorem dressedPol_eq (hK : 0 < K) (hB : IntegrableOn (bracket K) (Ioi 0)) :
    dressedPol K = polRow K (outer K) + π ^ 2 * polPi K (outer K) := by
  have hK4 : K + 4 ≠ 0 := by positivity
  rw [Bridge.dressedPol_eq_bracket hK hB, integral_bracket hK hB, (has_comb hK).2]
  simp only [polRow, polPi, outer, Matrix.cons_val]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20]
  field_simp
  ring

end

end Main

/-- **The dressed polarization is the combination of the outer functions**, for every `K > 0`. -/
theorem polarizationStatement : PolarizationStatement := fun _ hK =>
  Main.dressedPol_eq hK (Bridge.integrableOn_bracket_of_decay hK (Bridge.kernel_decay hK))

end QED.FourLoop.DressedLoop.Num
end
