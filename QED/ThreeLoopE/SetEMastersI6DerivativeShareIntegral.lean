/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeShareData
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The fixed-word primitive in the share coordinate

The share density contributes a factor of the reciprocal odds.
A constant coefficient gives a zero letter. A coefficient linear in
the physical share gives the pole at minus one.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog.HPL

namespace QED.ThreeLoopE

open I6MovingLetter (zero negShare)
open I6PeriodExpr

/-- The compact share integrand with its fixed-word data. -/
@[expose] noncomputable def i6ShareIntegrand (P : I6PeriodExpr) (s : ℝ) : ℝ :=
  s⁻¹ * evaluate (i6ShareOfOdds s) (fun w => i6MovingHPL 1 w s) (fun _ => 1) (i6MovingReg 1) P

theorem i6_shareIntegral :
    IntegrableOn (i6ShareIntegrand i6ShareData) (Ioo (0 : ℝ) 1) ∧
      deriv setEI6F 0 = ((∫ s in Ioo (0 : ℝ) 1, i6ShareIntegrand i6ShareData s : ℝ) : ℂ) := by
  let f (w : ℝ) := ∫ h in Ioi (0 : ℝ), i6DerivativeTwo w h
  let g (w : ℝ) := (i6DerivW w)⁻¹ *
    evaluate w (fun z => i6MovingHPL 1 z (w / (1 - w))) (fun _ => 1) (i6MovingReg 1) i6ShareData
  obtain ⟨ho, hi⟩ := i6_integrable_twoDim
  have he : f =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] g := by
    filter_upwards [hi, ae_restrict_mem (μ := volume) measurableSet_Ioo] with w hw hw'
    obtain ⟨hs, he⟩ := i6_odds_mem_inv hw'
    have h : IntegrableOn (i6DerivativeTwo (i6ShareOfOdds (w / (1 - w)))) (Ioi 0) := by
      rwa [he]
    have e := i6_shareData_fiber hs h
    rwa [he] at e
  have hg : IntegrableOn g (Ioo (0 : ℝ) (1 / 2)) := ho.congr he
  have ee (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ((1 + s) ^ 2)⁻¹ * g (i6ShareOfOdds s) = i6ShareIntegrand i6ShareData s := by
    have hs0 := hs.1
    have hp : 0 < 1 + s := by positivity
    have e : (i6ShareOfOdds s) / (1 - i6ShareOfOdds s) = s := by
      unfold i6ShareOfOdds
      have h : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp; ring
      rw [h]
      field_simp
    unfold g i6ShareIntegrand
    rw [e, ← mul_assoc, ← div_eq_mul_inv, i6DerivW, i6_shareOfOdds_density hs]
  refine ⟨((i6_integrable_shareOfOdds g).mp hg).congr
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ ee)), ?_⟩
  rw [deriv_setEI6F_zero_eq_twoDim]
  congr 1
  change (∫ w in Ioo (0 : ℝ) (1 / 2), f w) = _
  rw [integral_congr_ae he, i6_integral_shareOfOdds, setIntegral_congr_fun measurableSet_Ioo ee]

/-- Prefix the primitive letter for each of the two allowed share powers. -/
@[expose] def i6SharePrimitive (P : I6PeriodExpr) : I6PeriodExpr :=
  P.map fun p =>
    {p with
      sharePower := 0
      shareWord := (if p.sharePower = 0 then zero else negShare) :: p.shareWord}

/-- Interpret a share expression as a real word combination with endpoint coefficients. -/
@[expose] noncomputable def i6ShareWords (P : I6PeriodExpr) : I6WordCombination :=
  P.map fun p => ((p.coefficient : ℝ) * (p.constants.map (i6MovingReg 1)).prod,p.shareWord)

theorem i6_sharePrimitive_deriv (P : I6PeriodExpr)
    (hp : ∀ p ∈ P, p.sharePower ≤ 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => i6MovingWordSum 1 s (i6ShareWords (i6SharePrimitive P)))
      (i6ShareIntegrand P s) s := by
  induction P with
  | nil =>
    simp only [i6ShareIntegrand, evaluate, List.map_nil, List.sum_nil, mul_zero,
      i6SharePrimitive, i6ShareWords, i6MovingWordSum]
    exact hasDerivAt_const _ _
  | cons p P ih =>
    let a := if p.sharePower = 0 then zero else negShare
    let c := (p.coefficient : ℝ) * (List.map (i6MovingReg 1) p.constants).prod
    have h := (i6_movingHPL_hasDerivAt_argument ⟨one_pos,le_rfl⟩ hs a p.shareWord).const_mul c
    have hI := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
    have hp' := hp p List.mem_cons_self
    simp only [i6SharePrimitive, i6ShareWords, List.map_cons, i6MovingWordSum] at hI ⊢
    have h' := (h.fun_add hI).congr_deriv
      (show c * (a.kernel 1 s * i6MovingHPL 1 p.shareWord s) + i6ShareIntegrand P s =
        i6ShareIntegrand (p :: P) s by
        have hK : a.kernel 1 s = s⁻¹ * i6ShareOfOdds s ^ p.sharePower := by
          have hs0 := hs.1
          have hS : 0 < 1 + s := by positivity
          have hm : p.sharePower = 0 ∨ p.sharePower = 1 := by omega
          rcases hm with he | he
          · simp [a, he, I6MovingLetter.kernel, I6MovingLetter.location]
          · simp only [a, he, Nat.one_ne_zero, ite_false, pow_one,
              I6MovingLetter.kernel, I6MovingLetter.location, sub_neg_eq_add, i6ShareOfOdds]
            field_simp
            ring
        rw [hK]
        simp only [i6ShareIntegrand, evaluate_cons, I6PeriodTerm.evaluate, c, mul_one]
        ring)
    exact h'

/-- The fixed-word share integrand is continuous inside its open interval. -/
theorem i6_shareIntegrand_continuous (P : I6PeriodExpr) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (i6ShareIntegrand P) s := by
  have hv : ContinuousAt (fun x : ℝ => x⁻¹) s := continuousAt_id.inv₀ hs.1.ne'
  apply hv.mul
  induction P with
  | nil => exact continuousAt_const
  | cons p P ih =>
    have h := ((i6_movingHPL_control ⟨one_pos,le_rfl⟩ p.shareWord).1 s hs).continuousAt
      (Ioo_mem_nhds hs.1 hs.2)
    have H := (((i6_shareOfOdds_hasDerivAt hs).continuousAt.pow p.sharePower).mul h).mul
      (continuousAt_const (y := (List.map (i6MovingReg 1) p.constants).prod))
    have he := (H.const_mul (p.coefficient : ℝ)).add ih
    convert he using 1
    funext x
    simp only [evaluate_cons, I6PeriodTerm.evaluate, mul_one, Pi.add_apply, Pi.mul_apply,
      Pi.pow_apply]

end QED.ThreeLoopE
