/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite lifts and restriction of an integrand to a neighborhood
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

theorem UniformDisk.near {f h : Family L} (hf : UniformDisk f)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, h t x = f t x) : UniformDisk h := by
  obtain ⟨F,⟨g,hg,hF⟩,he'⟩ := hf
  let H (w : ℂ) := if w.im = 0 then h w.re else F w
  have hk : H =ᶠ[𝓝 (0:ℂ)] F := by
    filter_upwards [((continuous_re.tendsto (0:ℂ)).eventually he)] with z hz
    unfold H
    split
    next hi => exact (funext hz).trans ((he' z.re).symm.trans
      (congrArg F (by apply Complex.ext <;> simp [hi])))
    next => rfl
  refine ⟨H,⟨g,hg,?_⟩,fun t => by simp [H]⟩
  filter_upwards [hk.eventuallyEq_nhds,hF] with z hh hz
  refine ⟨by rw [hh.self_of_nhds]; exact hz.1, fun x => ⟨?_,?_⟩⟩
  · exact (hz.2 x).1.congr_of_eventuallyEq (hh.mono fun _ he => congrFun he x)
  · rw [hh.self_of_nhds]
    exact (hz.2 x).2

namespace EntireLift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {u v : ℝ → E}

theorem add (hu : EntireLift u) (hv : EntireLift v) : EntireLift (fun t => u t + v t) := by
  obtain ⟨U,hU,he⟩ := hu
  obtain ⟨V,hV,hf⟩ := hv
  exact ⟨fun z => U z + V z,hU.add hV,fun t => by simp only [he,hf]⟩

theorem sub (hu : EntireLift u) (hv : EntireLift v) : EntireLift (fun t => u t - v t) := by
  obtain ⟨U,hU,he⟩ := hu
  obtain ⟨V,hV,hf⟩ := hv
  exact ⟨fun z => U z - V z,hU.sub hV,fun t => by simp only [he,hf]⟩

theorem mul {a b : ℝ → ℂ} (ha : EntireLift a) (hb : EntireLift b) :
    EntireLift (fun t => a t * b t) := by
  obtain ⟨U,hU,he⟩ := ha
  obtain ⟨V,hV,hf⟩ := hb
  exact ⟨fun z => U z * V z,hU.mul hV,fun t => by simp only [he,hf]⟩

theorem continuous (hu : EntireLift u) : Continuous u := by
  obtain ⟨U,hU,he⟩ := hu
  rw [show u = U ∘ Complex.ofReal from (funext he).symm]
  exact hU.continuous.comp continuous_ofReal

theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i, EntireLift (f i)) : EntireLift (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (1:ℂ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem analytic [CompleteSpace E] (hu : EntireLift u) (t : ℝ) : AnalyticAt ℝ u t := by
  obtain ⟨U,hU,he⟩ := hu
  rw [show u = U ∘ Complex.ofReal from (funext he).symm]
  exact ((hU.analyticAt (ofRealCLM t)).restrictScalars (𝕜:=ℝ)).comp (ofRealCLM.analyticAt t)

end EntireLift

end
end QED.PowerCounting
end
