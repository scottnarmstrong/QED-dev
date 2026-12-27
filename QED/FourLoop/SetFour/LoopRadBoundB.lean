/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRadTensor
public import QED.FourLoop.SetFour.LoopRadReduce
public import QED.FourLoop.SetFour.LoopChordIntegrable

/-!
# Group IV(b): the bound of the renormalized loop with an inner photon

* `radTensor_eq`: at a fixed photon parameter the renormalized tensor is the integral over the loop
  momentum of the loops with five sites, whose inner photon is already integrated;
* `exists_radTensor_bound`: the tensor is integrable in the photon parameter. The integral of its
  norm is small for soft photons and decays in the smallest photon momentum.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

/-- **The inner photon integrated first.** -/
theorem radTensor_eq {s : ℝ} (hs : 0 < s) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    radTensor s k₁ k₃ a u ρ = ((Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ L, radRing s k₁ k₃ L a u ρ :=
  radTensor_eq_of hs (integrable_selfFive hs) (integrable_vertFive hs) (integrable_pairFive hs)
    k₁ k₃ a u ρ

/-- **The bound of the renormalized loop**, integrated over the photon parameter. -/
theorem exists_radTensor_bound : ∃ C δ : ℝ, 0 < δ ∧
    ∀ (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4),
      IntegrableOn (fun s => radTensor s k₁ k₃ a u ρ) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), ‖radTensor s k₁ k₃ a u ρ‖ ≤
        C * (min 1 (‖k₁‖ + ‖k₃‖) ^ δ * (1 + min ‖k₁‖ (min ‖k₃ - k₁‖ ‖k₃‖)) ^ (-δ)) := by
  obtain ⟨A, hA, hP⟩ := exists_pieceBounds
  exact radTensor_bound_of hA hP measurable_radFive
    (fun _ hf m => aestronglyMeasurable_radFive hf m) fun _ hs => radTensor_eq hs

end QED.FourLoop.LoopB

end
