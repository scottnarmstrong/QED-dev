/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkSoft
import QED.TwoLoop.ClassLimit
import QED.GradedProof.X1CFactor
import QED.GradedProof.X0Sep

/-!
# Finite sums of rotated integrals

`Rotates R F`: at every positive prescription the energy-first integral of the family `F` exists
and is `i³` times the integral over the rotated path, which converges absolutely and is continuous
in the parameters, also where the prescription vanishes. The class is closed under finite linear
combinations. It contains the electron lines of a word times a family with the decay of three
propagators (`rotates_word`), and so the light-by-light tensor (`rotates_tensor`).
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.TwoLoop (jointEnergyFirstIntegrable jointEnergyFirstIntegral)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainPilot.KS (Physical)
open QED.WickModel (Params)

variable {Ω : Type*} [TopologicalSpace Ω] {R : Route Ω} {F G : Ω → CLoops → ℂ}

/-- The energy-first integrals of the family `F` are absolutely convergent integrals over the
rotated path. -/
structure Rotates (R : Route Ω) (F : Ω → CLoops → ℂ) : Prop where
  integrable : ∀ ω, 0 < R.ε ω → jointEnergyFirstIntegrable 3 fun ℓ => F ω fun s => cv (ℓ s)
  eq : ∀ ω, 0 < R.ε ω → jointEnergyFirstIntegral 3 (fun ℓ => F ω fun s => cv (ℓ s)) =
    I ^ 3 * ∫ ℓ, turned R F ω ℓ
  flat : ∀ ω, Integrable (turned R F ω)
  cont : Continuous fun ω => ∫ ℓ, turned R F ω ℓ

theorem Tilt.rotates [FirstCountableTopology Ω] {m : ℕ} {a : Fin m → Fin 3 → ℤ} {e : Fin m → ℕ}
    (H : Tilt R a e F) (hc : Fair a e) : Rotates R F :=
  ⟨fun _ hω => H.integrable_of hc hω, fun _ hω => H.integral_eq_of hc hω, H.turned_integrable_of hc,
    H.continuous_integral_of hc⟩

theorem Rotates.const_mul (h : Rotates R F) (z : ℂ) : Rotates R fun ω w => z * F ω w := by
  have e (ω : Ω) : turned R (fun ω w => z * F ω w) ω = fun ℓ => z * turned R F ω ℓ := rfl
  refine ⟨fun ω hω => QED.TwoLoop.ClassLimit.jointEnergyFirstIntegrable_const_mul z
    (h.integrable ω hω), fun ω hω => ?_, fun ω => ?_, ?_⟩
  · rw [QED.TwoLoop.ClassLimit.jointEnergyFirstIntegral_const_mul, h.eq ω hω, e,
      integral_const_mul]
    ring
  · rw [e]
    exact (h.flat ω).const_mul z
  · simp only [e, integral_const_mul]
    exact continuous_const.mul h.cont

theorem Rotates.sum {ι : Type*} (s : Finset ι) {F : ι → Ω → CLoops → ℂ}
    (h : ∀ i ∈ s, Rotates R (F i)) : Rotates R fun ω w => ∑ i ∈ s, F i ω w := by
  have e (ω : Ω) : turned R (fun ω w => ∑ i ∈ s, F i ω w) ω =
      fun ℓ => ∑ i ∈ s, turned R (F i) ω ℓ := rfl
  refine ⟨fun ω hω => QED.GradedProof.X0.jointEnergyFirstIntegrable_sum' s fun i hi =>
    (h i hi).integrable ω hω, fun ω hω => ?_, fun ω => ?_, ?_⟩
  · rw [QED.GradedProof.X1C.jointEnergyFirstIntegral_finsetSum _ _ fun i hi =>
      (h i hi).integrable ω hω, e, integral_finsetSum _ fun i hi => (h i hi).flat ω, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).eq ω hω
  · rw [e]
    exact integrable_finsetSum _ fun i hi => (h i hi).flat ω
  · have e' (ω : Ω) : ∫ ℓ, turned R (fun ω w => ∑ i ∈ s, F i ω w) ω ℓ =
        ∑ i ∈ s, ∫ ℓ, turned R (F i) ω ℓ := by
      rw [e, integral_finsetSum _ fun i hi => (h i hi).flat ω]
    simp only [e']
    exact continuous_finsetSum _ fun i hi => (h i hi).cont

theorem Rotates.congr (h : Rotates R F) (he : ∀ ω w, G ω w = F ω w) : Rotates R G := by
  have : G = F := funext fun ω => funext fun w => he ω w
  exact this ▸ h

theorem Rotates.add (h : Rotates R F) (h' : Rotates R G) : Rotates R fun ω w => F ω w + G ω w := by
  have := Rotates.sum (R := R) Finset.univ (F := ![F, G]) (by
    intro i _
    fin_cases i
    · exact h
    · exact h')
  exact this.congr fun ω w => by simp

/-! ### The light-by-light words -/

variable {X : Params} {M : ℝ}

theorem corner_bound {f : Corner (topQ X) → ℂ} (hf : Continuous f) : ∃ B, ∀ ω, ‖f ω‖ ≤ B := by
  have : CompactSpace (Corner (topQ X)) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B, fun ω => hB ω (mem_univ ω)⟩

/-- The electron lines of a word, with a coefficient that depends on the parameters, times a family
with the decay of three propagators. -/
theorem rotates_word (h : Physical X) (hM : X.m ≤ M) (W : Word) (hW : W.mode = none →
    W.masked = true) (v : Fin 4 → ℝ) {c : Corner (topQ X) → ℂ} (hc : Continuous c)
    {G : Corner (topQ X) → CLoops → ℂ}
    (hG : Tilt (shellRoute X) (sdWardRows W.o) photonExpo G) :
    Rotates (shellRoute X) fun ω w => c ω *
      W.part X.m M ω.1.1 (restMomentum X.m) (shellQ X.m ω.1.2) v w * G ω w := by
  obtain ⟨B, hB⟩ := corner_bound hc
  have hT := ((Tilt.weight (R := shellRoute X) (a := sdWardRows W.o) hc hB).mul
    (W.tilt_part h hM v)).mul hG
  rw [zero_add] at hT
  exact hT.rotates (W.fair hW)

/-- **The light-by-light tensor** times a family with the decay of three propagators. -/
theorem rotates_tensor (h : Physical X) (hM : X.m ≤ M) (μ ρ α β : Fin 4)
    {G : Corner (topQ X) → CLoops → ℂ}
    (hG : ∀ o, Tilt (shellRoute X) (sdWardRows o) photonExpo G) :
    Rotates (shellRoute X) fun ω w => tensorKer X.m M ω.1.1 (restMomentum X.m)
      (shellQ X.m ω.1.2) μ ρ α β w * G ω w := by
  simp only [tensorKer, mul_assoc (sdSoftVertexNorm 1), Finset.sum_mul]
  refine Rotates.const_mul (Rotates.sum _ fun u₁ _ => Rotates.sum _ fun u₀ _ =>
    Rotates.sum _ fun u₂ _ => Rotates.sum _ fun o _ => Rotates.sum _ fun g _ =>
    Rotates.sum _ fun j _ => Rotates.sum _ fun bump _ => Rotates.sum _ fun a _ =>
    Rotates.sum _ fun b _ => ?_) _
  exact rotates_word h hM ⟨o, g, false, some bump, j, sdParamSpinPairs a b⟩ (by simp) _
    continuous_const (hG o)

end QED.FourLoop.Link

end
