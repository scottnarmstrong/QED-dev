/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphGroupB

/-!
# The limit of a group of graphs near rest

At admissible regulators and for counterterms renormalized on shell through order `e⁴`, the
amplitude of any selection of one-particle irreducible graphs of order nine has a limit `ε → 0⁺` for
all external momenta near rest, and this limit is differentiable at rest (`exists_vertex`).
`exists_vertex_IVb` is the case of group IV(b).
-/

@[expose] public section

open Filter Topology
open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.PowerCounting (vertex0)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetEFixed (EntryLim VertexFun)

namespace QED.FourLoop.Ring

variable {P : Params} {D : Ct}

/-- **The limit of a group near rest, and its differentiability.** -/
theorem exists_vertex (hp : Regulated P) (hd : lower P D) (S : Selection) :
    ∃ V : VertexFun, ChainProof.SetECtNumLink.LinkDiff P.m V ∧
      ∀ᶠ x in 𝓝 (restMomentum P.m, restMomentum P.m),
        EntryLim (fun ε p' p => shapeAmplitude S P D p' p ε) x.1 x.2 (V x.1 x.2) := by
  let Sel : Selection := fun C g => IsOnePI C ∧ S C g
  have hc : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
      (g : Graded.Grading κ), Graded.gradedOrder κ g = 9 → Sel C g → IsOnePI C :=
    fun _ _ _ h => h.1
  have hr := PowerCounting.Joint.at_rest hp
  let W : (Fin 4 → ℝ) × (Fin 4 → ℝ) → Fin 2 → Fin 4 → ℝ := fun x =>
    GradedProof.X1D.pairY x.1 x.2
  have hW : Differentiable ℝ W := by
    refine differentiable_pi.2 fun s => ?_
    fin_cases s
    · exact differentiable_fst
    · exact differentiable_snd
  refine ⟨vertex0 P D Sel 9, fun μ i j => ?_, ?_⟩
  · exact (PowerCounting.Joint.pair hp hd Sel le_rfl hc
      (x := W (restMomentum P.m, restMomentum P.m)) hr μ i j).comp _ (hW _)
  · have h := hW.continuous.continuousAt.eventually (PowerCounting.Joint.open_region
      (x := W (restMomentum P.m, restMomentum P.m)) hr)
    exact h.mono fun x hx => PowerCounting.Network.family hp hd Sel le_rfl hc hx

theorem exists_vertex_IVb (hp : Regulated P) (hd : lower P D) :
    ∃ V : VertexFun, ChainProof.SetECtNumLink.LinkDiff P.m V ∧
      ∀ᶠ x in 𝓝 (restMomentum P.m, restMomentum P.m),
        EntryLim (fun ε p' p => amplitudeIVb P D p' p ε) x.1 x.2 (V x.1 x.2) := by
  have h := exists_vertex hp hd (fun C g => IsSetIVb C g)
  rwa [shapeAmplitude_IVb] at h

end QED.FourLoop.Ring

end
