/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlipEntries
public import QED.FourLoop.PowerCounting.JointWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A normalized polynomial path gives the soft Pauli value
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.SpinFlip
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop
open QED.ChainProof
open QED.TwoLoop.PauliZero (restMomentum)
variable {m t e : ℝ} {V : OrderNine.Vertex} {F : ℂ × ℂ}
open QED.ChainProof.SetECtNumLink (linkProj)
open Joint (Transforms)

def rate (P : Params) (D : Ct) :=
  vertexD P D (fun C _ => IsOnePI C) 9 (outgoing P.m) (incoming P.m)

def base (P : Params) (D : Ct) :=
  total0 P D (restMomentum P.m) (restMomentum P.m)

def pathSignal (P : Params) (D : Ct) (t : ℝ) :=
  signal t (total0 P D (outgoing P.m t) (incoming P.m t))

theorem rate_correct (hp : Regulated P) (hd : OrderNine.lower P D) (μ i j : Fin 4) :
    Varies (fun t => total0 P D (outgoing P.m t) (incoming P.m t) μ i j)
      (rate P D μ i j) := by
  apply vary_total hp hd _ (outgoing_curve _) (incoming_curve _)
  rw [rest_out,rest_in]
  apply Nearby.same (interval_pos hp (by decide))
  · simp [restMomentum,dot_eq,pow_two]
  · exact hp.hm

theorem path_derivative (hp : Regulated P) (hd : OrderNine.lower P D) :
    HasDerivAt (pathSignal P D) (sixteen (base P D) (rate P D)) 0 := by
  have h := signal_derivative (X:=fun t => total0 P D (outgoing P.m t) (incoming P.m t))
    (W:=rate P D) (fun μ i j => (rate_correct hp hd μ i j).slope)
  rw [rest_out,rest_in] at h
  exact h

def pauliPath (P : Params) (D : Ct) (t : ℝ) :=
  formFactorProj₂ P.e P.m (outgoing P.m t) (incoming P.m t)
    (total0 P D (outgoing P.m t) (incoming P.m t))

theorem path_pair (hp : Regulated P) (hd : OrderNine.lower P D) (h : Transforms P D)
    (ht : t ≠ 0) :
    pathSignal P D t = 2 * (P.e:ℂ) * t * pauliPath P D t := by
  have hs := pair hp.hm ht
  obtain ⟨F,hF,_⟩ := Joint.form_factors hp hd h hs (Network.on_shell hp hd hs)
  rw [eq_formFactorProj_of_isFormFactorPair hp.he hp.hm.ne' hs.1 hs.2.1 hs.2.2.2.2 hF] at hF
  exact isolate hp.hm hF

theorem path_limit (hp : Regulated P) (hd : OrderNine.lower P D) (h : Transforms P D) :
    Tendsto (pauliPath P D) (𝓝[≠] 0) (𝓝 ((P.e:ℂ)⁻¹ * linkProj P.m (total0 P D))) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨Q,hQ,hq⟩ := ((Joint.covariance hp hd).mpr h).uniform_of_tendsto P.e
    (Joint.pauli hp hd h) η hη
  have ht : ∀ᶠ t : ℝ in 𝓝 0, 4*P.m^2*t^2 < Q :=
    (show Continuous (fun t : ℝ => 4*P.m^2*t^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hQ))
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hv (hx : t ≠ 0)
  have hs := pair hp.hm hx
  rw [dist_eq_norm_sub]
  exact hq _ _ hs (by rwa [square]) _ (Network.on_shell hp hd hs)

theorem path_zero (hp : Regulated P) (hd : OrderNine.lower P D) (h : Transforms P D) :
    pathSignal P D 0 = 0 := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have hs := (ht.const_mul (2 * (P.e:ℂ))).mul (path_limit hp hd h)
  rw [mul_zero,zero_mul] at hs
  apply tendsto_nhds_unique ((path_derivative hp hd).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
  exact hs.congr' (eventually_mem_nhdsWithin.mono fun _ hx => (path_pair hp hd h hx).symm)

theorem sixteen_eq (hp : Regulated P) (hd : OrderNine.lower P D) (h : Transforms P D) :
    sixteen (base P D) (rate P D) = 2 * linkProj P.m (total0 P D) := by
  have hv := path_derivative hp hd
  rw [hasDerivAt_iff_tendsto_slope_zero] at hv
  have he := ofReal_ne_zero.mpr hp.he
  have hz := (path_limit hp hd h).const_mul (2 * (P.e:ℂ))
  rw [← mul_assoc,mul_assoc 2, mul_inv_cancel₀ he,mul_one] at hz
  apply tendsto_nhds_unique hv
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [zero_add,path_zero hp hd h,sub_zero,path_pair hp hd h ht,Complex.real_smul,ofReal_inv]
  have h₀ := ofReal_ne_zero.mpr ht
  field_simp

end
end QED.PowerCounting.SpinFlip
end
