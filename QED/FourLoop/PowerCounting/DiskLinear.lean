/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic lifts, dominated disks and the real derivative of the integral
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open Metric
variable {r : ℝ} {z : ℂ}

def EntireLift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (u : ℝ → E) :=
  ∃ U : ℂ → E, Differentiable ℂ U ∧ ∀ t : ℝ, U t = u t

theorem EntireLift.const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : E) :
    EntireLift (fun _ => c) := ⟨fun _ => c,differentiable_const c,fun _ => rfl⟩

def UniformDisk (f : Family L) :=
  ∃ G : ℂ → Loops L → ℂ, Controlled G ∧ ∀ t : ℝ, G t = f t

def tangent (f : Family L) (x : Loops L) := deriv (fun t => f t x) 0

namespace UniformDisk
variable {f h : Family L}

theorem congr (hf : UniformDisk f) (he : ∀ t x, h t x = f t x) : UniformDisk h :=
  (show h = f from funext (fun t => funext (he t))) ▸ hf

theorem zero : UniformDisk (L:=L) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0,⟨fun _ => 0,integrable_zero _ _ _,Eventually.of_forall fun _ =>
    ⟨continuous_const,fun _ => ⟨differentiableAt_const _,by simp⟩⟩⟩,fun _ => rfl⟩

theorem add (hf : UniformDisk f) (hh : UniformDisk h) :
    UniformDisk (fun t x => f t x + h t x) := by
  obtain ⟨F,⟨a,ha,hF⟩,he⟩ := hf
  obtain ⟨H,⟨b,hb,hH⟩,hh⟩ := hh
  refine ⟨fun w x => F w x + H w x,⟨a+b,ha.add hb,?_⟩,fun t => by simp only [he,hh]⟩
  filter_upwards [hF,hH] with z hu hv
  exact ⟨hu.1.add hv.1,fun x => ⟨((hu.2 x).1.add (hv.2 x).1),
    (norm_add_le _ _).trans (add_le_add (hu.2 x).2 (hv.2 x).2)⟩⟩

theorem mul {u : ℝ → ℂ} (hu : EntireLift u) (hf : UniformDisk f) :
    UniformDisk (fun t x => u t * f t x) := by
  obtain ⟨U,hd,hu⟩ := hu
  obtain ⟨F,⟨a,ha,hF⟩,he⟩ := hf
  refine ⟨fun w x => U w * F w x,⟨_,ha.const_mul (‖U 0‖+1),?_⟩,fun t => by simp only [hu,he]⟩
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), ‖U z‖ < ‖U 0‖+1 :=
    hd.continuous.norm.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hF,hh] with z hv ht
  refine ⟨continuous_const.mul hv.1,fun x => ⟨(hd z).mul (hv.2 x).1,?_⟩⟩
  rw [norm_mul]
  exact mul_le_mul ht.le (hv.2 x).2 (norm_nonneg _) (by positivity)

theorem scale (c : ℂ) (hf : UniformDisk f) :
    UniformDisk (fun t x => c * f t x) := mul (.const c) hf

theorem sum {ι : Type*} (I : Finset ι) (f : ι → Family L)
    (h : ∀ i ∈ I, UniformDisk (f i)) :
    UniformDisk (fun t x => ∑ i ∈ I, f i t x) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero (L:=L)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    exact (h.1.add (ih h.2)).congr (fun _ _ => Finset.sum_insert hi)

theorem analytic (hf : UniformDisk f) : AnalyticAt ℝ (fun t => ∫ x, f t x) 0 ∧
    Integrable (tangent f) ∧ HasDerivAt (fun t => ∫ x, f t x) (∫ x, tangent f x) 0 := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨ha,hi,hd⟩ := hF.analytic
  have he' : tangent f = diskDeriv F 0 := by
    funext x
    have hh : HasDerivAt (fun z => F z x) (diskDeriv F 0 x) ((0:ℝ):ℂ) := by
      rw [ofReal_zero]
      exact ((hF.choose_spec.2.self_of_nhds.2 x).1).hasDerivAt
    simpa only [tangent,he] using hh.comp_ofReal.deriv
  rw [he']
  have h0 : AnalyticAt ℝ (fun w => ∫ x, F w x) (ofRealCLM 0) := by
    simpa using (ha.restrictScalars (𝕜:=ℝ))
  have ha' := h0.comp (ofRealCLM.analyticAt 0)
  have hd' : HasDerivAt (fun w => ∫ x, F w x) (∫ x, diskDeriv F 0 x) ((0:ℝ):ℂ) := by
    simpa using hd
  exact ⟨by simpa only [Function.comp_def,ofRealCLM_apply,he] using ha',hi,
    by simpa only [he] using hd'.comp_ofReal⟩

end UniformDisk

end
end QED.PowerCounting
end
