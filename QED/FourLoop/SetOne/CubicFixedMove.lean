/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndSCMass.lean,
SetCRegBndDeriv.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicShellMove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The charge and mass subtractions for two insertions
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open Sample
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink
open QED.TwoLoop.VPUnit (regKernel)

variable {p q T : ℝ}

def charge (p q t : ℝ) := ∫ x in (0 : ℝ)..1, regKernel t (p^2) (q^2) x

theorem charge_move (hp : 0 < p) (hpq : p < q) (ht : 0 < T)
    (ha : p^2 ≠ T) (hb : q^2 ≠ T) :
    extra (p^2) (q^2) T (charge p q) =
      ∫ x in (0 : ℝ)..1, reg3 T (p^2) (q^2) x := by
  have hq := hp.trans hpq
  unfold charge
  simp_rw [← integral_ladderSoft_coefficient_eq,
    ← QED.ChainProof.SetCRegDisp.integral_ladderSoft_coefficient_eq]
  refine extra_interval (sq_pos_of_pos hp) (sq_pos_of_pos hq) ht
    (fun t h => (int_single_shell one_pos hp hpq h).continuousOn_mul
      (show Continuous (fun x : ℝ => x^2) by fun_prop).continuousOn) ?_
  intro x hx
  rw [extra_mul,← line_extra hp hpq.le ht ha hb (scOut_shell_pos hx)]

private def massDensity (p q t x : ℝ) :=
  x * deriv (fun s => s * vpPhotonT 1 p q t s) (shellArg 1 x)

private theorem int_mass (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) :
    IntervalIntegrable (massDensity p q T) volume 0 1 := by
  let R := vpPhotonT 1 p q T
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
  refine Measure.integrableOn_of_bounded (M := 4/T) (by simp) ?_ ?_
  · exact (measurable_id.mul
      ((measurable_deriv (fun s => s * R s)).comp (measurable_shellArg 1))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  let s := shellArg 1 x
  have hs : 0 < s := scOut_shell_pos hx
  have hdR := hasDerivAt_vpPhotonT one_pos hp (hp.trans_le hpq) hT hs
  have hd := (hasDerivAt_id s).mul (hdR.congr_deriv hdR.deriv.symm)
  change HasDerivAt (fun t => t * R t) (1 * R s + s * deriv R s) s at hd
  have hR := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
  change 0 ≤ R s at hR
  have hR' := vpPhotonT_le_single one_pos hp hpq hT hs.le
  have hD := mul_abs_deriv_vpPhotonT_le one_pos hp hpq hT hs
  rw [one_pow, mul_one] at hR' hD
  change ‖x * deriv (fun t => t * R t) s‖ ≤ _
  rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos hx.1, one_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hx.2.le).trans
  calc
    _ ≤ R s + s * |deriv R s| := by
      simpa only [abs_of_nonneg hR, abs_mul, abs_of_pos hs] using
        abs_add_le (R s) (s * deriv R s)
    _ ≤ 1 / (s + T) + 3 / (s + T) := add_le_add hR' hD
    _ = 4 / (s + T) := by ring
    _ ≤ 4 / T := div_le_div_of_nonneg_left (by norm_num) hT (le_add_of_nonneg_left hs.le)

private theorem diff_product {F : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ F x) :
    deriv (fun t => t * F t) x = F x + x * deriv F x := by
  have hd := (hasDerivAt_id' x).mul h.hasDerivAt
  change HasDerivAt (fun t => t * F t) (1 * F x + x * deriv F x) x at hd
  rw [hd.deriv, one_mul]

theorem mass_move (hp : 0 < p) (hpq : p < q) (ht : 0 < T)
    (ha : p^2 ≠ T) (hb : q^2 ≠ T) :
    extra (p^2) (q^2) T (fun c => vpInsertW c (p^2) (q^2)) =
      shell3 T (p^2) (q^2) := by
  have hq := hp.trans hpq
  have ea := sq_pos_of_pos hp
  have eb := sq_pos_of_pos hq
  have e : extra (p^2) (q^2) T (fun c => vpInsertW c (p^2) (q^2)) =
      extra (p^2) (q^2) T (fun c => ∫ x in (0 : ℝ)..1, massDensity p q c x) := by
    rw [extra,extra,vpInsertW_eq_dressed_deriv hp hq ht,
      vpInsertW_eq_dressed_deriv hp hq eb,vpInsertW_eq_dressed_deriv hp hq ea]
    rfl
  rw [e,shell3_eq_dressed_deriv hp hq ht]
  refine extra_interval ea eb ht (fun _ h => int_mass hp hpq.le h) ?_
  intro x hx
  have hs := scOut_shell_pos hx
  have d {c : ℝ} (h : 0 < c) := diff_product
    (hasDerivAt_vpPhotonT one_pos hp hq h hs).differentiableAt
  have d' := diff_product (hasDerivAt_line3 one_pos hp hq ht hs).differentiableAt
  dsimp only [massDensity,extra]
  rw [d ht,d ea,d eb,d',line_extra hp hpq.le ht ha hb hs,slope_extra hp hpq.le ht ha hb hs]
  dsimp only [extra]
  ring

end
end QED.ChainPilot.Cubic
end
