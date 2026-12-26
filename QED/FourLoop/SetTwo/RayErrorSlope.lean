/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorPhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The real error is differentiable and obeys the weighted derivative bound
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

open QED.OrderNine QED.GradedProof QED.ChainProof QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli
open QED.ChainPilot.KS (Physical)

private theorem smooth_axis {f : ℂ → ℂ} (hp : Regulated P) (hf : Resolvent.Fits P f)
    (hs : 0 < s) : DifferentiableAt ℝ (fun z : ℝ => (f ↑(P.m^2*z : ℝ)).re) s := by
  have hv := hf.2 _ (real_mem hp (mul_nonneg (sq_nonneg P.m) hs.le))
  have hd : DifferentiableAt ℝ (fun u : ℝ => (f u).re) (P.m^2*s) :=
    hv.differentiableAt.hasDerivAt.real_of_complex.differentiableAt
  exact hd.comp s (differentiableAt_id.const_mul _)

theorem smooth (hp : Physical P) (hs : 0 < s) : DifferentiableAt ℝ (error P) s := by
  obtain ⟨f,hf⟩ := exists_valid hp
  have h := hp.toRegulated
  have h1 := smooth_axis h (valid_fit h hf) hs
  have h2 := smooth_axis h (eligible_ref h) hs
  have ht := Tube.Second.threshold_pos h
  have he : error P =ᶠ[𝓝 s] (fun x : ℝ => factor P * (f ↑(P.m^2*x : ℝ)).re -
      units P * (reference P ↑(P.m^2*x : ℝ)).re) := by
    filter_upwards [lt_mem_nhds hs] with x hx
    have hz : -(Tube.Second.threshold P ^ 2) < P.m^2*x :=
      (neg_lt_zero.mpr (sq_pos_of_pos ht)).trans_le (mul_nonneg (sq_nonneg _) hx.le)
    rw [error,KS.pol,hf.2 _ hz,Tube.Second.form,axis_model h hx.le,
      ← Complex.ofReal_pow,Complex.div_ofReal_re,factor]
    ring
  exact ((h1.const_mul (factor P)).sub (h2.const_mul (units P))).congr_of_eventuallyEq he

theorem factor_pos (hp : Fermions P) : 0 < factor P := by
  have he := hp.he
  unfold factor
  positivity

theorem norm_budget (hp : Physical P) {ε : ℝ}
    (h : Weighted ε (remainder (flavors P) leptonRep P.e P.mγ P.Λ)) (hs : 0 < s) :
    |error P s| ≤ factor P * P.m * ε * Real.sqrt s := by
  have hm := hp.hm
  have hk := factor_pos (fermions hp.toRegulated)
  have hq : 0 < P.m^2*s := by positivity
  rw [real_error hp hs.le, abs_mul, abs_of_pos hk]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (h.value _ hq))
    hk.le).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
  ring
theorem slope_budget (hp : Physical P) {ε : ℝ} (hε : 0 ≤ ε)
    (h : Weighted ε (remainder (flavors P) leptonRep P.e P.mγ P.Λ)) (hs : 0 < s) :
    s * |deriv (error P) s| ≤ 2 * (factor P * P.m * ε) * Real.sqrt s := by
  have hm := hp.hm
  have hk := factor_pos (fermions hp.toRegulated)
  have hq : 0 < P.m^2*s := by positivity
  have ht : Tendsto (fun y : ℝ => P.m^2*y) (𝓝 s) (𝓝 (P.m^2*s)) :=
    tendsto_const_nhds.mul tendsto_id
  rw [mul_comm, ← le_div_iff₀ hs, ← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (by positivity)
  filter_upwards [lt_mem_nhds hs, ht.eventually (h.near _ hq)] with y hy hxy
  let E := remainder (flavors P) leptonRep P.e P.mγ P.Λ
  change (P.m^2*s) * ‖E (P.m^2*y) - E (P.m^2*s)‖ ≤
    2*ε*Real.sqrt (P.m^2*s)*|P.m^2*y - P.m^2*s| at hxy
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hm.le, ← mul_sub,abs_mul,
    abs_of_nonneg (sq_nonneg P.m)] at hxy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, real_error hp hy.le, real_error hp hs.le,
    ← mul_sub, ← Complex.sub_re, abs_mul, abs_of_pos hk]
  have hn : ‖E (P.m^2*y) - E (P.m^2*s)‖ ≤
      2*ε*(P.m*Real.sqrt s)*(P.m^2*|y-s|)/(P.m^2*s) :=
    (le_div_iff₀ hq).2 (by rw [mul_comm]; exact hxy)
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hn) hk.le).trans_eq ?_
  field_simp

theorem budget (hp : Physical P) {ε : ℝ} (hε : 0 ≤ ε)
    (h : Weighted ε (remainder (flavors P) leptonRep P.e P.mγ P.Λ)) :
    Estimate (factor P * P.m * ε) (error P) :=
  ⟨mul_nonneg (mul_pos (factor_pos (fermions hp.toRegulated)) hp.hm).le hε,
    fun _ hs => smooth hp hs, fun _ hs => norm_budget hp h hs,
    fun _ hs => slope_budget hp hε h hs⟩

/-- No restriction on the relative speed of the two photon limits. -/
theorem rate (hp : Fermions P) (hC : 0 < C) :
    ∀ᶠ p in photons, Estimate C (error (atPair P p)) := by
  have hk := mul_pos (factor_pos hp) hp.hm
  filter_upwards [hp.physical, weighted hp.config (div_pos hC hk)] with p hx hw
  have h := budget hx (div_pos hC hk).le hw
  change Estimate (factor P * P.m * (C / (factor P * P.m))) (error (atPair P p)) at h
  rwa [mul_div_cancel₀ _ hk.ne'] at h

end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
