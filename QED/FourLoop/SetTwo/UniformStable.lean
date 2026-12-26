/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UniformModulus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exchange a covered second-order limit with any pointwise family
-/

@[expose] public section
open MeasureTheory Filter Topology Complex Metric
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
noncomputable section
variable {G : ℂ → ℂ} {r c : ℝ} {z : ℂ}
variable {X : Type} {A : X → Prop} {F : ℝ → X → ℂ}

theorem Cover.stable {ι : Type*} {l : Filter ι} {g : ι → X} {x : X} (h : Cover A F)
    (h₀ : ∀ y, A y → F 0 y = 0) (hx : A x) (ha : ∀ᶠ i in l, A (g i))
    (ht : ∀ᶠ u : ℝ in 𝓝 0, Tendsto (fun i => F u (g i)) l (𝓝 (F u x))) :
    Tendsto (fun i => second (fun v => F v (g i))) l (𝓝 (second (fun v => F v x))) := by
  obtain ⟨K,hk⟩ := h.modulus h₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hn : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have hK : Tendsto (fun u : ℝ => K*‖u‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id.norm.const_mul K).tendsto (x:=(0:ℝ))
  have h3 : 0 < ε/3 := by positivity
  have hs : ∀ᶠ u : ℝ in 𝓝[≠] 0, K*‖u‖ < ε/3 :=
    nhdsWithin_le_nhds (hK.eventually (gt_mem_nhds h3))
  obtain ⟨u,⟨hu,hb⟩,hv,hw⟩ := ((hk.and hs).and
    (nhdsWithin_le_nhds (ht.and (hn.eventually ht)))).exists
  have hh : Tendsto (fun i => evenQuot (fun v => F v (g i)) u) l
      (𝓝 (evenQuot (fun v => F v x) u)) := (hv.add hw).div_const _
  filter_upwards [ha,Metric.tendsto_nhds.mp hh _ h3] with i hi hit
  have h1 := (hu (g i) hi).trans_lt hb
  have h2 := (hu x hx).trans_lt hb
  rw [dist_comm] at h1
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add h1 hit) h2).trans_eq (by ring))
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
