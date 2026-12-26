/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UniformQuadratic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Coefficient convergence from pointwise tests on a real interval
-/

@[expose] public section
open MeasureTheory Filter Topology Complex Metric
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
noncomputable section
variable {G : ℂ → ℂ} {r c : ℝ} {z : ℂ}
variable {X : Type} {A : X → Prop} {F : ℝ → X → ℂ}

theorem Cover.modulus (h : Cover A F) (h₀ : ∀ x, A x → F 0 x = 0) :
    ∃ K : ℝ, ∀ᶠ u in 𝓝[≠] (0:ℝ), ∀ x, A x →
      dist (evenQuot (fun v => F v x) u) (second (fun v => F v x)) ≤ K*‖u‖ := by
  obtain ⟨G,c,_,hg,he⟩ := h
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp hg
  refine ⟨(2*(c/r^2))/r,?_⟩
  have hn : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have hu : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have hm := hu.eventually (ball_mem_nhds _ hr)
  have hv : ∀ᶠ u in 𝓝[≠] (0:ℝ), ∀ x, A x →
      evenQuot (fun v => F v x) u = quad (fun z => G z x) u := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds he,nhdsWithin_le_nhds (hn.eventually he)]
      with u hu ha hk
    intro x hx
    have hz : G 0 x = 0 := by simpa [h₀ x hx] using he.self_of_nhds x hx
    rw [evenQuot,quad_eq (G:=fun z => G z x) hz (ofReal_ne_zero.mpr hu),
      ← ha x hx,← hk x hx,ofReal_neg]
  filter_upwards [hv,hm] with u hu' hm'
  intro x hx
  have hz : G 0 x = 0 := by simpa [h₀ x hx] using he.self_of_nhds x hx
  have hd := quad_diff (G:=fun z => G z x) hr (fun z h => (hb z h x hx).1.differentiableWithinAt)
  have ht := (hd.continuousOn.continuousAt (ball_mem_nhds _ hr)).tendsto.comp hu
  have hh : Tendsto (evenQuot (fun v => F v x)) (𝓝[≠] 0) (𝓝 (quad (fun z => G z x) 0)) :=
    ht.congr' (hv.mono fun _ h => (h x hx).symm)
  rw [hu' x hx,second,hh.limUnder_eq]
  simpa only [Complex.norm_real] using
    quad_near (G:=fun z => G z x) hr hz (fun z h => hb z h x hx) hm'
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
