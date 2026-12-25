/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonShape
public import QED.TotalProof.LeptonIntRho
public import QED.Chain.SetCKernel
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.ThreeLoop.A3Six
public import QED.Frozen.ThreeLoop.A1SixSetA
public import QED.Frozen.ThreeLoop.A1SixSetC
public import QED.Frozen.VPChain.A1SixSetB
import QED.Frozen.ThreeLoop.IntegralPiHatFourEqA1SixSetA
import QED.Frozen.VPChain.IntegralChainTwoEqA1SixSetB
import QED.Chain.SetCValue
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The vacuum-polarization integrals of the three-loop terms with heavy leptons

Integrability and algebra of the outer integrals of the frozen (Mu₄) and (Mu₅) and of the three
set terms of `QED/TotalProof/LeptonShape.lean` (decision D-72). All statements hold for all real
mass ratios.

## Main statements

* `a2SixVac_one`: (Mu₇), `a2SixVac 1 = a1SixSetA + a1SixSetC + 3 * VPChain.a1SixSetB`.
* `intervalIntegrable_a2SixVac_a3Six`: (Mu₈).
* `intervalIntegrable_setAHeavy`, `intervalIntegrable_setBPair`,
  `intervalIntegrable_setCHeavy`: the integrands of the set terms.
* `a2SixVac_eq_sets`, `a3Six_eq_setBPair`, `setBPair_comm`: the split of (Mu₄) and (Mu₅) into the
  set terms.

## Method

With `s = x²/(1-x)`, the factor `1 - x` cancels the growth of one polarization function, which is
at most linear in `s`, and the other one is at most `-ln(1-x)/3` times a constant. The kernel
`κ⁽⁴⁾` needs no bound of its own: `κ⁽⁴⁾ Π̂(s)` is integrable by the set (c) integral of the sealed
two-loop analysis, and `Π̂(y² s) / Π̂(s)` is bounded.
-/

@[expose] public section

open Real MeasureTheory Set QED.ThreeLoop

namespace QED.TotalProof.LeptonInt

/-! ### The photon variable -/

private theorem photon_nonneg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ x ^ 2 / (1 - x) :=
  div_nonneg (sq_nonneg x) (by linarith [hx.2])

private theorem monotoneOn_photon : MonotoneOn (fun x : ℝ => x ^ 2 / (1 - x)) (Ioo 0 1) :=
  fun _ ha _ hb h => div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ha.1.le h 2)
    (by linarith [hb.2]) (by linarith)

private theorem one_sub_mul_sq_photon {x y : ℝ} (hx : x < 1) :
    (1 - x) * (y ^ 2 * (x ^ 2 / (1 - x))) = y ^ 2 * x ^ 2 := by
  have : 1 - x ≠ 0 := by linarith
  field_simp

private theorem restrict_Ioc_eq_Ioo :
    volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
  (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm

/-- A function monotone on `[0, ∞)`, taken at `y² x²/(1-x)`, is measurable on `(0, 1)`. -/
private theorem aemeasurable_photon {f : ℝ → ℝ} (hf : ∀ s s', 0 ≤ s → s ≤ s' → f s ≤ f s')
    (y : ℝ) : AEMeasurable (fun x => f (y ^ 2 * (x ^ 2 / (1 - x))))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ ha _ hb h =>
    hf _ _ (mul_nonneg (sq_nonneg y) (photon_nonneg ha))
      (mul_le_mul_of_nonneg_left (monotoneOn_photon ha hb h) (sq_nonneg y))

private theorem aemeasurable_two (y : ℝ) :
    AEMeasurable (fun x => piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
  aemeasurable_photon (fun _ _ => piHatTwo_mono) y

private theorem intervalIntegrable_of_Ioo_bound {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)))
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, ‖f x‖ ≤ g x) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hg ⊢
  exact Integrable.mono' hg hf ((ae_restrict_mem measurableSet_Ioo).mono h)

/-- `Π̂⁽²⁾(x²/(1-x)) ≤ -ln(1-x)/3`. -/
theorem piHatTwo_photon_le_log {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    piHatTwo (x ^ 2 / (1 - x)) ≤ -log (1 - x) / 3 := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have hs := photon_nonneg hx
  refine (piHatTwo_le_log hs).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [← log_inv]
  refine log_le_log (by linarith) ?_
  have e : 1 + x ^ 2 / (1 - x) = (1 - x + x ^ 2) / (1 - x) := by field_simp
  rw [e, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by nlinarith [hx.1, hx.2]) h1.le

private theorem intervalIntegrable_log_one_sub :
    IntervalIntegrable (fun x : ℝ => log (1 - x)) volume 0 1 := by
  have := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  simpa using this

/-! ### Integrability -/

theorem intervalIntegrable_setAHeavy (y : ℝ) :
    IntervalIntegrable (fun x => (1 - x) * piHatFour (y ^ 2 * (x ^ 2 / (1 - x)))) volume 0 1 := by
  obtain ⟨C, hC, hle⟩ := piHatFour_le_mul
  refine intervalIntegrable_of_Ioo_bound (intervalIntegrable_const (c := y ^ 2 * C))
    ((aemeasurable_const.sub aemeasurable_id).mul
      (aemeasurable_photon (fun _ _ => piHatFour_mono) y)).aestronglyMeasurable fun x hx => ?_
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have hs := photon_nonneg hx
  rw [Real.norm_of_nonneg (mul_nonneg h1 (piHatFour_sq_mul_nonneg y hs))]
  refine (mul_le_mul_of_nonneg_left (hle _ (mul_nonneg (sq_nonneg y) hs)) h1).trans ?_
  rw [← mul_assoc, one_sub_mul_sq_photon hx.2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg y) (pow_le_one₀ hx.1.le hx.2.le)) hC

theorem intervalIntegrable_setBPair (y z : ℝ) :
    IntervalIntegrable (fun x => (1 - x) * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) *
      piHatTwo (z ^ 2 * (x ^ 2 / (1 - x)))) volume 0 1 := by
  refine intervalIntegrable_of_Ioo_bound
    ((intervalIntegrable_log_one_sub.neg.div_const 3).const_mul (y ^ 2 / 15 * max 1 (z ^ 2)))
    (((aemeasurable_const.sub aemeasurable_id).mul (aemeasurable_two y)).mul
      (aemeasurable_two z)).aestronglyMeasurable fun x hx => ?_
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have hs := photon_nonneg hx
  have hy := piHatTwo_sq_mul_nonneg y hs
  have hz := piHatTwo_sq_mul_nonneg z hs
  have ha : (1 - x) * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) ≤ y ^ 2 / 15 := by
    refine (mul_le_mul_of_nonneg_left
      (piHatTwo_le_div (mul_nonneg (sq_nonneg y) hs)) h1).trans ?_
    rw [← mul_div_assoc, one_sub_mul_sq_photon hx.2]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg y) (pow_le_one₀ hx.1.le hx.2.le)) (by norm_num)
  have hb : piHatTwo (z ^ 2 * (x ^ 2 / (1 - x))) ≤ max 1 (z ^ 2) * (-log (1 - x) / 3) :=
    (piHatTwo_mul_le (sq_nonneg z) hs).trans (mul_le_mul_of_nonneg_left
      (piHatTwo_photon_le_log hx) (zero_le_one.trans (le_max_left _ _)))
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1 hy) hz)]
  refine (mul_le_mul ha hb hz (by positivity)).trans (le_of_eq ?_)
  simp only [Pi.neg_apply]
  ring

theorem kappaFour_eq_setCKappa (x : ℝ) : kappaFour x = QED.Chain.setCKappa x := by
  simp only [kappaFour, fFour, QED.Chain.setCKappa, QED.Chain.setCF4, QED.Chain.setCR1,
    QED.Chain.setCR2, QED.Chain.setCR3, QED.Chain.setCR4, QED.Chain.setCR5, QED.Polylog.Li]

private theorem setC_integrand_eq (x : ℝ) :
    QED.Chain.setCLambda x * QED.Chain.setCDeltaAlpha x =
      (kappaFour x - 2 * (1 - x) * piHatTwo (x ^ 2 / (1 - x))) *
        piHatTwo (x ^ 2 / (1 - x)) := by
  rw [kappaFour_eq_setCKappa]; rfl

/-- `κ⁽⁴⁾(x) Π̂(y² x²/(1-x))` is integrable for every `y`. -/
theorem intervalIntegrable_kappaFour_mul (y : ℝ) :
    IntervalIntegrable (fun x => kappaFour x * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))))
      volume 0 1 := by
  have h1 : IntervalIntegrable (fun x => kappaFour x * piHatTwo (x ^ 2 / (1 - x)))
      volume 0 1 := by
    refine (QED.Chain.intervalIntegrable_setC.add
      ((intervalIntegrable_setBPair 1 1).const_mul 2)).congr fun x _ => ?_
    simp only [setC_integrand_eq, one_pow, one_mul]
    ring
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1 ⊢
  have hm : AEMeasurable (fun x => piHatTwo (x ^ 2 / (1 - x)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa only [one_pow, one_mul] using aemeasurable_two 1
  have h2 := Integrable.mul_bdd (c := max 1 (y ^ 2)) h1
    ((aemeasurable_two y).div hm).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
      have h0 : 0 < piHatTwo (x ^ 2 / (1 - x)) :=
        piHatTwo_pos (div_pos (pow_pos hx.1 2) (by linarith [hx.2]))
      rw [Pi.div_apply, Real.norm_of_nonneg
        (div_nonneg (piHatTwo_sq_mul_nonneg y (photon_nonneg hx)) h0.le), div_le_iff₀ h0]
      exact piHatTwo_mul_le (sq_nonneg y) (photon_nonneg hx))
  refine h2.congr ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_)
  have h0 : 0 < piHatTwo (x ^ 2 / (1 - x)) :=
    piHatTwo_pos (div_pos (pow_pos hx.1 2) (by linarith [hx.2]))
  simp only [Pi.div_apply]
  field_simp

theorem intervalIntegrable_setCHeavy (y : ℝ) :
    IntervalIntegrable (fun x => (kappaFour x - 2 * (1 - x) * piHatTwo (x ^ 2 / (1 - x))) *
      piHatTwo (y ^ 2 * (x ^ 2 / (1 - x)))) volume 0 1 := by
  refine ((intervalIntegrable_kappaFour_mul y).sub
    ((intervalIntegrable_setBPair 1 y).const_mul 2)).congr fun x _ => ?_
  simp only [one_pow, one_mul]
  ring

/-- **(Mu₈)** The integrands of the outer integrals in (Mu₄) and (Mu₅) are integrable. -/
theorem intervalIntegrable_a2SixVac_a3Six (y z : ℝ) :
    IntervalIntegrable (fun x : ℝ => (1 - x) * piHatFour (y ^ 2 * (x ^ 2 / (1 - x))) +
        kappaFour x * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) +
        (1 - x) * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) ^ 2) volume 0 1 ∧
      IntervalIntegrable (fun x : ℝ => (1 - x) * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) *
        piHatTwo (z ^ 2 * (x ^ 2 / (1 - x)))) volume 0 1 := by
  refine ⟨(((intervalIntegrable_setAHeavy y).add (intervalIntegrable_kappaFour_mul y)).add
    (intervalIntegrable_setBPair y y)).congr fun x _ => ?_, intervalIntegrable_setBPair y z⟩
  ring

/-! ### The split into the set terms -/

/-- (Mu₄) is the sum of the set (a), (c) and (b) terms of one heavy lepton. -/
theorem a2SixVac_eq_sets (y : ℝ) :
    a2SixVac y = setAHeavy y + (setCHeavy y + 2 * setBPair 1 y) + setBPair y y := by
  have iA := intervalIntegrable_setAHeavy y
  have iC := intervalIntegrable_setCHeavy y
  have iB := (intervalIntegrable_setBPair 1 y).const_mul 2
  have iD := intervalIntegrable_setBPair y y
  unfold a2SixVac setAHeavy setCHeavy setBPair
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add iC iB,
    ← intervalIntegral.integral_add iA (iC.add iB),
    ← intervalIntegral.integral_add (iA.add (iC.add iB)) iD]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [one_pow, one_mul]
  ring

/-- (Mu₅) is twice the chain of the two bubbles. -/
theorem a3Six_eq_setBPair (u v : ℝ) : a3Six u v = 2 * setBPair u v := rfl

theorem setBPair_comm (u v : ℝ) : setBPair u v = setBPair v u := by
  unfold setBPair
  exact intervalIntegral.integral_congr fun x _ => mul_right_comm _ _ _

/-! ### The electron mass -/

/-- **(Mu₇)** For a loop of the electron's own mass the 18 diagrams are the sets (a), (c) and
three times the chain (b). -/
theorem a2SixVac_one : a2SixVac 1 = a1SixSetA + a1SixSetC + 3 * VPChain.a1SixSetB := by
  have hA := integral_piHatFour_eq_a1SixSetA
  have iA : IntervalIntegrable (fun x : ℝ => (1 - x) * piHatFour (x ^ 2 / (1 - x)))
      volume 0 1 := by
    simpa only [one_pow, one_mul] using intervalIntegrable_setAHeavy 1
  obtain ⟨iB, hB⟩ : IntervalIntegrable (fun x : ℝ => (1 - x) * piHatTwo (x ^ 2 / (1 - x)) ^ 2)
      volume 0 1 ∧ ∫ x in (0 : ℝ)..1, (1 - x) * piHatTwo (x ^ 2 / (1 - x)) ^ 2 =
        VPChain.a1SixSetB := VPChain.integral_chainTwo_eq_a1SixSetB
  have iC := QED.Chain.intervalIntegrable_setC
  have hC := QED.Chain.integral_setC_eq_aSetC
  have hC' : QED.Chain.aSetC = a1SixSetC := rfl
  rw [← hA, ← hC', ← hC, ← hB, ← intervalIntegral.integral_add iA iC,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (iA.add iC) (iB.const_mul 3), a2SixVac]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [one_pow, one_mul, setC_integrand_eq]
  ring

end QED.TotalProof.LeptonInt

end
